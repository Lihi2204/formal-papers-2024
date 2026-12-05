module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.ConsensusDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Consensus Multi-Agent System TBG Predefined-Time Convergence and Witnesses

Formalization of time-varying generalized TBG (`A(t) = α ∂_t μ(0, t) / μ(0, t)`) and blowing-up
TBG (`A(t) = α / (t_p - t)`) initial-value-problem predefined-time convergence for Theorems 4.9
(`\label{thxx}`, `pre9.4.tex:809-908`) and 4.12 (`\label{tha22}`, `pre9.4.tex:994-1022`) of
`arXiv:2409.03188`, together with joint-hypothesis non-degeneracy witnesses.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_03188

section ConsensusLyapunovTheorems

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma isConsensusMASEquilibrium_zero [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} (A0 varrho : ℝ)
    {xStar : V → AgentVec n} (hcons : IsConsensusFeasible xStar)
    (hgrad : ∀ i : V, gradient (f i) (xStar i) = 0) :
    IsConsensusMASEquilibrium W f A0 varrho xStar 0 := by
  have hLx := (graphLapApply_eq_zero_iff hL xStar).mpr (isConsensusFeasible_iff.mp hcons)
  have hLw : graphLapApply W (0 : V → AgentVec n) = 0 := by funext i; simp
  rw [isConsensusMASEquilibrium_iff]
  intro i
  rw [hgrad i, congrFun hLx i, congrFun hLw i]
  simp

private lemma lyapunov_genTBG_gronwall {Vfun V' : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp k b : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (hk : 0 < k) (hb : 0 ≤ b)
    (hV : ∀ t : ℝ, 0 ≤ t → HasDerivAt Vfun (V' t) t)
    (hle : ∀ t : ℝ, 0 ≤ t → V' t ≤ -k * (mu0Deriv t / mu 0 t) * Vfun t + b) :
    ∀ t : ℝ, 0 ≤ t → Vfun t ≤ b / k + genTBGEnvelope mu k 1 t 0 * max (Vfun 0) 0 := by
  intro t ht
  let G : ℝ → ℝ := fun s ↦ (Vfun s - b / k) * (mu 0 s) ^ k
  have hk_ne : k ≠ 0 := hk.ne'
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt G
      ((V' s + k * (mu0Deriv s / mu 0 s) * (Vfun s - b / k)) * (mu 0 s) ^ k) s := fun s hs ↦ by
    have hmu0s := hB.mu0_pos s hs.1
    have hpow : (mu 0 s) ^ (k - 1) = (mu 0 s) ^ k * (mu 0 s)⁻¹ := by
      rw [show (k - 1 : ℝ) = k + (-1) by ring, Real.rpow_add hmu0s, Real.rpow_neg_one]
    convert ((hV s hs.1).sub_const (b / k)).mul
      ((hB.hasDerivAt_mu0 s hs.1).rpow_const (Or.inl hmu0s.ne')) using 1
    rw [hpow]; simp only [div_eq_mul_inv]; ring
  have hG_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (V' s + k * (mu0Deriv s / mu 0 s) * (Vfun s - b / k)) * (mu 0 s) ^ k ≤ 0 := fun s hs ↦ by
    have hpow_pos := Real.rpow_pos_of_pos (hB.mu0_pos s hs.1) k
    have hlog := hB.log_deriv_ge_one s hs.1
    have hb_le : b ≤ b * (mu0Deriv s / mu 0 s) := by nlinarith
    have hid : -k * (mu0Deriv s / mu 0 s) * (Vfun s - b / k) =
        -k * (mu0Deriv s / mu 0 s) * Vfun s + b * (mu0Deriv s / mu 0 s) := by
      field_simp [hk_ne]; ring
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s hs.1]) hpow_pos.le
  have hG_le : G t ≤ G 0 :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG_deriv s
        (by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs ↦ hG_nonpos s
        (by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hG0 : G 0 ≤ max (Vfun 0) 0 := by
    simp only [G, hB.mu_self 0 le_rfl, Real.one_rpow, mul_one]
    linarith [div_nonneg hb hk.le, le_max_left (Vfun 0) 0]
  have hmu0t := hB.mu0_pos t ht
  have hpow_pos := Real.rpow_pos_of_pos hmu0t k
  have hmul := mul_le_mul_of_nonneg_right (hG_le.trans hG0) (inv_nonneg.mpr hpow_pos.le)
  have hmut0 : mu t 0 = (mu 0 t)⁻¹ := by
    have hcoc := hB.cocycle_zero 0 t le_rfl ht
    rw [hB.mu_self 0 le_rfl] at hcoc
    exact eq_inv_of_mul_eq_one_left hcoc
  rw [show G t * ((mu 0 t) ^ k)⁻¹ = Vfun t - b / k by
      dsimp only [G]; rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one],
    show max (Vfun 0) 0 * ((mu 0 t) ^ k)⁻¹ = genTBGEnvelope mu k 1 t 0 * max (Vfun 0) 0 by
      rw [genTBGEnvelope_apply, hmut0, Real.inv_rpow hmu0t.le k, one_mul, mul_comm]] at hmul
  linarith

private lemma lyapunov_icoTBG_gronwall {Vfun V' : ℝ → ℝ} {tp k b : ℝ}
    (htp : 0 < tp) (hk : 0 < k) (hb : 0 ≤ b)
    (hV : ∀ t ∈ Set.Ico 0 tp, HasDerivAt Vfun (V' t) t)
    (hle : ∀ t ∈ Set.Ico 0 tp, V' t ≤ -(k / (tp - t)) * Vfun t + b) :
    ∀ t ∈ Set.Ico 0 tp, Vfun t ≤ b * tp / k + ((tp - t) / tp) ^ k * max (Vfun 0) 0 := by
  intro t ht
  let c : ℝ := b * tp / k
  let H : ℝ → ℝ := fun s ↦ (Vfun s - c) * (tp - s) ^ (-k)
  have hk_ne : k ≠ 0 := hk.ne'
  have hsub_ico : Set.Icc 0 t ⊆ Set.Ico 0 tp := Set.Icc_subset_Ico_right ht.2
  have hH_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt H
      ((V' s + (k / (tp - s)) * (Vfun s - c)) * (tp - s) ^ (-k)) s := fun s hs ↦ by
    have hs_ico := hsub_ico hs
    have hts_pos := sub_pos.mpr hs_ico.2
    have hpow : (tp - s) ^ (-k - 1) = (tp - s) ^ (-k) * (tp - s)⁻¹ := by
      rw [show (-k - 1 : ℝ) = -k + (-1) by ring, Real.rpow_add hts_pos, Real.rpow_neg_one]
    have hd2 : HasDerivAt (fun r ↦ (tp - r) ^ (-k)) ((-1) * (-k) * (tp - s) ^ (-k - 1)) s :=
      ((hasDerivAt_id s).const_sub tp).rpow_const (Or.inl hts_pos.ne')
    convert ((hV s hs_ico).sub_const c).mul hd2 using 1
    rw [hpow]; simp only [div_eq_mul_inv]; ring
  have hH_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (V' s + (k / (tp - s)) * (Vfun s - c)) * (tp - s) ^ (-k) ≤ 0 := fun s hs ↦ by
    have hs_ico := hsub_ico hs
    have hts_pos := sub_pos.mpr hs_ico.2
    have hpow_pos := Real.rpow_pos_of_pos hts_pos (-k)
    have hone_le : 1 ≤ tp / (tp - s) := (one_le_div hts_pos).mpr (by linarith [hs_ico.1])
    have hb_le : b ≤ (k / (tp - s)) * c := by
      rw [show (k / (tp - s)) * c = b * (tp / (tp - s)) by
        dsimp only [c]; field_simp [hk_ne, hts_pos.ne']]
      nlinarith
    have hid : -(k / (tp - s)) * (Vfun s - c) =
        -(k / (tp - s)) * Vfun s + (k / (tp - s)) * c := by ring
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s hs_ico]) hpow_pos.le
  have hH_le : H t ≤ H 0 :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_deriv s
        (by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs ↦ hH_nonpos s
        (by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs))
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hH0 : H 0 ≤ max (Vfun 0) 0 * tp ^ (-k) := by
    simp only [H, sub_zero]
    exact mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ c from by dsimp only [c]; positivity, le_max_left (Vfun 0) 0])
      (Real.rpow_pos_of_pos htp (-k)).le
  have htt_pos := sub_pos.mpr ht.2
  have hpow_pos := Real.rpow_pos_of_pos htt_pos k
  have hmul := mul_le_mul_of_nonneg_right (hH_le.trans hH0) hpow_pos.le
  rw [show H t * (tp - t) ^ k = Vfun t - c by
      simp only [H, Real.rpow_neg htt_pos.le]; rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne',
        mul_one],
    show max (Vfun 0) 0 * tp ^ (-k) * (tp - t) ^ k = ((tp - t) / tp) ^ k * max (Vfun 0) 0 by
      rw [Real.rpow_neg htp.le, Real.div_rpow htt_pos.le htp.le]; ring] at hmul
  linarith

private lemma consensus_genTBG_ivp_setup [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha varrho L : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t))
    (hf_lip : ∀ i : V, IsMSmooth L (f i)) {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0) :
    (∀ t ∈ Set.Ici (0 : ℝ), 0 < A t) ∧
      ∃ x w : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ w 0 = w0) ∧
        IsConsensusMASTrajectory W f A varrho x w ∧
        (∀ x' w' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ w' 0 = w0) →
          IsConsensusMASTrajectory W f A varrho x' w' →
          ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
        (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) := by
  have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Ici 0) :=
    fun s hs ↦ (hB.hasDerivAt_mu0 s hs).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Ici 0) :=
    (continuousOn_const.mul (hB.continuousOn_mu0Deriv.div hmu0_cont
      fun s hs ↦ (hB.mu0_pos s hs).ne')).congr hA
  have hA_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact mul_pos halpha (lt_of_lt_of_le zero_lt_one (hB.log_deriv_ge_one t ht))
  have hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory W hf_lip hA_cont hA_ne varrho x0 w0
  exact ⟨hA_pos, x, w, hinit, htraj, huniq,
    consensusMASTrajectory_zeroMean_of_tangency htraj hA_ne
      (fun i ↦ (hf_lip i).hasLocallyLipschitzGrad) hinit.1 hinit_mean hgrad_sub⟩

private lemma consensus_genTBG_ivp_setup_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha varrho M Mtilde : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t))
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0) :
    (∀ t ∈ Set.Ici (0 : ℝ), 0 < A t) ∧
      ∃ x w : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ w 0 = w0) ∧
        IsConsensusMASTrajectory W f A varrho x w ∧
        (∀ x' w' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ w' 0 = w0) →
          IsConsensusMASTrajectory W f A varrho x' w' →
          ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
        (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) := by
  have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Ici 0) :=
    fun s hs ↦ (hB.hasDerivAt_mu0 s hs).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Ici 0) :=
    (continuousOn_const.mul (hB.continuousOn_mu0Deriv.div hmu0_cont
      fun s hs ↦ (hB.mu0_pos s hs).ne')).congr hA
  have hA_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact mul_pos halpha (lt_of_lt_of_le zero_lt_one (hB.log_deriv_ge_one t ht))
  have hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory_of_genSmooth W hf_loc hf hA_cont hA_ne varrho x0 w0
  exact ⟨hA_pos, x, w, hinit, htraj, huniq,
    consensusMASTrajectory_zeroMean_of_tangency htraj hA_ne hf_loc hinit.1 hinit_mean hgrad_sub⟩

private lemma consensus_icoTBG_ivp_setup [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {tp alpha varrho L : ℝ} (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hf_lip : ∀ i : V, IsMSmooth L (f i)) {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0) :
    (∀ t ∈ Set.Ico 0 tp, 0 < A t) ∧
      ∃ x w : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ w 0 = w0) ∧
        IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
        (∀ x' w' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ w' 0 = w0) →
          IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
          ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
        (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) := by
  have hA_cont : ContinuousOn A (Set.Ico 0 tp) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (Set.mem_Ico.mp ht).2.ne').congr hA
  have hA_pos : ∀ t ∈ Set.Ico 0 tp, 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact div_pos halpha (sub_pos.mpr ht.2)
  have hA_ne : ∀ t ∈ Set.Ico 0 tp, A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectoryOnIco W htp hf_lip hA_cont hA_ne varrho x0 w0
  refine ⟨hA_pos, x, w, hinit, htraj, huniq, fun t ht ↦ ?_⟩
  exact consensusMASTrajectory_zeroMean_of_tangency_on ht.1
    (fun s hs ↦ isConsensusMASTrajectoryOnIco_iff.mp htraj s (Set.Icc_subset_Ico_right ht.2 hs))
    (fun s hs ↦ hA_ne s (Set.Icc_subset_Ico_right ht.2 hs))
    (fun i ↦ (hf_lip i).hasLocallyLipschitzGrad) hinit.1 hinit_mean hgrad_sub

private lemma consensus_icoTBG_ivp_setup_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {tp alpha varrho M Mtilde : ℝ} (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0) :
    (∀ t ∈ Set.Ico 0 tp, 0 < A t) ∧
      ∃ x w : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ w 0 = w0) ∧
        IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
        (∀ x' w' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ w' 0 = w0) →
          IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
          ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
        (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) := by
  have hA_cont : ContinuousOn A (Set.Ico 0 tp) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (Set.mem_Ico.mp ht).2.ne').congr hA
  have hA_pos : ∀ t ∈ Set.Ico 0 tp, 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact div_pos halpha (sub_pos.mpr ht.2)
  have hA_ne : ∀ t ∈ Set.Ico 0 tp, A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectoryOnIco_of_genSmooth W htp hf_loc hf hA_cont hA_ne varrho x0 w0
  refine ⟨hA_pos, x, w, hinit, htraj, huniq, fun t ht ↦ ?_⟩
  exact consensusMASTrajectory_zeroMean_of_tangency_on ht.1
    (fun s hs ↦ isConsensusMASTrajectoryOnIco_iff.mp htraj s (Set.Icc_subset_Ico_right ht.2 hs))
    (fun s hs ↦ hA_ne s (Set.Icc_subset_Ico_right ht.2 hs))
    hf_loc hinit.1 hinit_mean hgrad_sub

private lemma genTBG_dissip_to_logDeriv {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) {A Vfun V' : ℝ → ℝ} {alpha r delta b : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t))
    (hdelta : 0 ≤ delta) (hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Vfun t)
    (hle : ∀ t ∈ Set.Ici (0 : ℝ), V' t ≤ -(A t / r) * Vfun t + delta * Vfun t + b) :
    ∀ t : ℝ, 0 ≤ t →
      V' t ≤ -(alpha / r - delta) * (mu0Deriv t / mu 0 t) * Vfun t + b := fun t ht ↦ by
  have hVt := hV_nn t ht
  have hlog := hB.log_deriv_ge_one t ht
  have hdelta_le : delta * Vfun t ≤ delta * (mu0Deriv t / mu 0 t) * Vfun t := by
    calc delta * Vfun t = delta * 1 * Vfun t := by ring
      _ ≤ delta * (mu0Deriv t / mu 0 t) * Vfun t := by gcongr
  have h0 := hle t ht; rw [hA t ht] at h0
  linarith only [h0, hdelta_le,
    show -(alpha * (mu0Deriv t / mu 0 t) / r) * Vfun t +
        delta * (mu0Deriv t / mu 0 t) * Vfun t + b =
        -(alpha / r - delta) * (mu0Deriv t / mu 0 t) * Vfun t + b by ring]

private lemma icoTBG_dissip_to_inv {tp : ℝ} {A Vfun V' : ℝ → ℝ} {alpha r delta b : ℝ}
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hdelta : 0 ≤ delta) (hV_nn : ∀ t ∈ Set.Ico 0 tp, 0 ≤ Vfun t)
    (hle : ∀ t ∈ Set.Ico 0 tp, V' t ≤ -(A t / r) * Vfun t + delta * Vfun t + b) :
    ∀ t ∈ Set.Ico 0 tp,
      V' t ≤ -((alpha / r - delta * tp) / (tp - t)) * Vfun t + b := fun t ht ↦ by
  have hVt := hV_nn t ht
  have hts_pos := sub_pos.mpr ht.2
  have hone : 1 ≤ tp / (tp - t) := (one_le_div hts_pos).mpr (by linarith [ht.1])
  have hdelta_le : delta * Vfun t ≤ (delta * tp / (tp - t)) * Vfun t := by
    calc delta * Vfun t = delta * 1 * Vfun t := by ring
      _ ≤ delta * (tp / (tp - t)) * Vfun t := by gcongr
      _ = (delta * tp / (tp - t)) * Vfun t := by ring
  have h0 := hle t ht; rw [hA t ht] at h0
  linarith only [h0, hdelta_le,
    show -((alpha / (tp - t)) / r) * Vfun t + (delta * tp / (tp - t)) * Vfun t + b =
        -((alpha / r - delta * tp) / (tp - t)) * Vfun t + b by ring]

private lemma icoTBG_sqrt_tendsto {tp k rho c V0 : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.sqrt ((2 / rho) * (c + ((tp - t) / tp) ^ k * V0)))
      (𝓝[<] tp) (𝓝 (Real.sqrt ((2 / rho) * c))) := by
  have ht_tend : Tendsto (fun t : ℝ ↦ t) (𝓝[<] tp) (𝓝 tp) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_tend : Tendsto (fun t : ℝ ↦ (tp - t) / tp) (𝓝[<] tp) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := tp)).sub ht_tend).div_const tp
  have hpow_tend : Tendsto (fun t : ℝ ↦ ((tp - t) / tp) ^ k) (𝓝[<] tp) (𝓝 0) := by
    conv_rhs => rw [← Real.zero_rpow hk.ne']
    exact (Real.continuousAt_rpow_const 0 k (Or.inr hk.le)).tendsto.comp hsub_tend
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  simpa using ((hpow_tend.mul_const V0).const_add c).const_mul (2 / rho)

/-- Initial-value-problem form of Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:893-907`) for a
time-varying generalized TBG gain `A(t) = α ∂_t μ(0, t) / μ(0, t)` satisfying `IsGenTBGBoundB`
around an equilibrium `(xStar, 0)` with `∇ f_i(xStar_i) = 0`. -/
theorem consensus_ivp_predefinedTime_genTBG [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha varrho M lam2 rho beta eps : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t)) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta)
    (heps : 0 < eps)
    (htp_eps : genTBGEnvelope mu (alpha / (rho + 3 * beta) -
          2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) 1 tp 0 *
        consensusLyapunovEnergy rho beta (x0 - xStar) w0 ≤
      (rho / 2) * eps ^ 2) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps := by
  obtain ⟨hA_pos, x, w, hinit, htraj, huniq, hzeroMean⟩ :=
    consensus_genTBG_ivp_setup W hB halpha hA hf hgrad_sub x0 w0 hinit_mean
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_zeroMean_dissip_on (Set.Ici 0) hL hA_pos hvarrho
    hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean (isConsensusMASTrajectory_iff.mp htraj)
    (fun t _ ↦ isConsensusMASEquilibrium_zero hL (A t) varrho hconsStar hgradStar)
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - 0)
  have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
  have hU_nn : 0 ≤ consensusUpsilon1 rho beta M lam2 := by
    rw [consensusUpsilon1_apply]
    exact le_trans (by positivity : 0 ≤ beta * lam2 / 2) (le_max_right _ _)
  have hgron := lyapunov_genTBG_gronwall hB hk le_rfl (fun s hs ↦ (hV' s hs).1)
    (genTBG_dissip_to_logDeriv hB hA (by positivity)
      (fun t _ ↦ consensusLyapunovEnergy_nonneg hrho hbeta _ _)
      (fun t ht ↦ by simpa only [add_zero] using (hV' t ht).2))
  have hV0_nn := consensusLyapunovEnergy_nonneg hrho hbeta (x 0 - xStar) (w 0 - 0)
  obtain ⟨hdis, hopt⟩ := consensus_predefinedTime_of_zeroMean hrho hbeta htp hk zero_lt_one heps
    hB (wStar := 0) hconsStar hzeroMean
    (fun t ht ↦ by simpa only [zero_div, zero_add, max_eq_left hV0_nn] using hgron t ht)
    (by simpa [hinit.1, hinit.2, sub_zero] using htp_eps)
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt⟩

/-- Predefined-time `[0, t_p)` form of Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:893-907`) for the
blowing-up TBG gain `A(t) = α / (t_p - t)` around an equilibrium `(xStar, 0)` with
`∇ f_i(xStar_i) = 0`. -/
theorem consensusOnIco_ivp_predefinedTime_tbg [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {tp alpha varrho M lam2 rho beta : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t)) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      (2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * tp) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
      (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) (𝓝[<] tp) (𝓝 0) ∧
      Tendsto (fun t ↦ ‖x t - xStar‖) (𝓝[<] tp) (𝓝 0) := by
  obtain ⟨hA_pos, x, w, hinit, htraj, huniq, hzeroMean⟩ :=
    consensus_icoTBG_ivp_setup W htp halpha hA hf hgrad_sub x0 w0 hinit_mean
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_zeroMean_dissip_on (Set.Ico 0 tp) hL hA_pos hvarrho
    hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean (isConsensusMASTrajectoryOnIco_iff.mp htraj)
    (fun t _ ↦ isConsensusMASEquilibrium_zero hL (A t) varrho hconsStar hgradStar)
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - 0)
  set k_ico : ℝ := alpha / (rho + 3 * beta) -
    (2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * tp
  have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
  have hU_nn : 0 ≤ consensusUpsilon1 rho beta M lam2 := by
    rw [consensusUpsilon1_apply]
    exact le_trans (by positivity : 0 ≤ beta * lam2 / 2) (le_max_right _ _)
  have hgron := lyapunov_icoTBG_gronwall htp hk le_rfl (fun s hs ↦ (hV' s hs).1)
    (icoTBG_dissip_to_inv hA (by positivity)
      (fun t _ ↦ consensusLyapunovEnergy_nonneg hrho hbeta _ _)
      (fun t ht ↦ by simpa only [add_zero] using (hV' t ht).2))
  have hV0_nn := consensusLyapunovEnergy_nonneg hrho hbeta (x 0 - xStar) (w 0 - 0)
  have hrhs_tend :
      Tendsto (fun t ↦ Real.sqrt ((2 / rho) * (0 + ((tp - t) / tp) ^ k_ico * Vfun 0)))
        (𝓝[<] tp) (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using
      icoTBG_sqrt_tendsto (tp := tp) (c := 0) (V0 := Vfun 0) (rho := rho) hk
  have hIco_mem : Set.Ico 0 tp ∈ 𝓝[<] tp :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT htp) Set.Ioo_subset_Ico_self
  have hx_tend : Tendsto (fun t ↦ ‖x t - xStar‖) (𝓝[<] tp) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrhs_tend
    filter_upwards [hIco_mem] with t ht
    have hts_pos : 0 < tp - t := sub_pos.mpr ht.2
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.le_sqrt (norm_nonneg _) (by positivity)]
    have hVt := hgron t ht
    rw [zero_mul, zero_div, zero_add, max_eq_left hV0_nn] at hVt
    rw [zero_add]
    exact (norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - 0)).trans
      (mul_le_mul_of_nonneg_left hVt (by positivity))
  refine ⟨x, w, hinit, htraj, huniq, hzeroMean, ?_, hx_tend⟩
  refine hx_tend.congr' ?_
  filter_upwards [hIco_mem] with t ht
  rw [consensusDisagree_eq_sub_of_consensusFeasible_zeroMean hconsStar (hzeroMean t ht)]

/-- Initial-value-problem form of Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:994-1022`): constructs
the unique global `[0, ∞)` trajectory `(x, w)` of MAS (4.11) from `(x0, w0)` under
`(M, Mtilde)`-generalized smoothness and locally Lipschitz gradients, verifies zero-mean invariance
under subspace tangency, and establishes the generalized-smoothness dissipation bound. -/
theorem consensus_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M Mtilde lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i)) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar wStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar))
          (V' t) t ∧
        V' t ≤ -(A0 / (rho + 3 * beta)) *
            consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
          (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) *
            consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
          (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
            (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory_const_of_genSmooth W hA0 hA hf_loc hf x0 w0
  have hzeroMean := consensusMASTrajectory_zeroMean_of_tangency htraj
    (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') hf_loc hinit.1 hinit_mean hgrad_sub
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, consensusLyapunovEnergy_genSmooth_hasDerivAt_le
    hL hA0 hA hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean htraj heq⟩

/-- Initial-value-problem form of Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:1021`): constructs
the unique global `[0, ∞)` trajectory `(x, w)` of MAS (4.11) from `(x0, w0)` under locally
Lipschitz gradients and `(M, Mtilde)`-generalized smoothness, verifies zero-mean invariance under
subspace tangency, and unconditionally establishes predefined-time neighborhood convergence. -/
theorem consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M Mtilde lam2 rho beta tp : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i)) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar wStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar)
    (htp : 0 < tp)
    (hk : 0 < A0 / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) :
    let k := A0 / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar)) 0
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      AchievesPredefinedTimeNeighborhoodConv x xStar tp
        (Real.sqrt ((2 / rho) * (b / k + V0 * Real.exp (-k * tp)))) := by
  intro k b V0
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, V', hV'⟩ :=
    consensus_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le hL hA0 hA hvarrho hf_loc hf hlam2 hlow
      hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean heq
  have hb : 0 ≤ b := by positivity
  have hconv := consensus_genSmooth_achievesPredefinedTimeNeighborhoodConv hrho hbeta hk hb htp
    ⟨V', fun t ht ↦ ⟨(hV' t ht).1, by
      have h1 := (hV' t ht).2
      have h2 : -(A0 / (rho + 3 * beta)) *
            consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
          (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) *
            consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) + b =
          -k * consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) + b := by
        dsimp only [k]; ring
      change V' t ≤ _ + b at h1; linarith only [h1, h2]⟩⟩
  dsimp only at hconv; rw [hinit.1, hinit.2] at hconv
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hconv⟩

/-- Initial-value-problem form of Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:1021`) for a
time-varying generalized TBG gain `A(t) = α ∂_t μ(0, t) / μ(0, t)` satisfying `IsGenTBGBoundB`
around an equilibrium `(xStar, 0)` with `∇ f_i(xStar_i) = 0`. -/
theorem consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv_genTBG
    [DecidableEq V] {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha varrho M Mtilde lam2 rho beta : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t)) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i)) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) :
    let k := alpha / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) w0) 0
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      AchievesPredefinedTimeNeighborhoodConv x xStar tp
        (Real.sqrt ((2 / rho) * (b / k + V0 * genTBGEnvelope mu k 1 tp 0))) := by
  intro k b V0
  obtain ⟨hA_pos, x, w, hinit, htraj, huniq, hzeroMean⟩ :=
    consensus_genTBG_ivp_setup_of_genSmooth W hB halpha hA hf_loc hf hgrad_sub x0 w0 hinit_mean
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_genSmooth_dissip_on (Set.Ici 0) hL hA_pos hvarrho
    hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean (isConsensusMASTrajectory_iff.mp htraj)
    (fun t _ ↦ isConsensusMASEquilibrium_zero hL (A t) varrho hconsStar hgradStar)
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - 0)
  have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
  have hU_nn : 0 ≤ consensusGenUpsilon2 rho beta M lam2 := by
    rw [consensusGenUpsilon2_apply]
    exact le_trans (by positivity : 0 ≤ beta * lam2 / 2) (le_max_right _ _)
  have hgron := lyapunov_genTBG_gronwall hB hk (by positivity) (fun s hs ↦ (hV' s hs).1)
    (genTBG_dissip_to_logDeriv hB hA (by positivity)
      (fun t _ ↦ consensusLyapunovEnergy_nonneg hrho hbeta _ _)
      (fun t ht ↦ (hV' t ht).2))
  refine ⟨x, w, hinit, htraj, huniq, hzeroMean, ?_⟩
  rw [achievesPredefinedTimeNeighborhoodConv_iff]
  refine ⟨htp, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := htp.le.trans ht
  have hVt := hgron t ht0
  have hV0_eq : max (Vfun 0) 0 = V0 := by simp only [V0, Vfun, hinit.1, hinit.2, sub_zero]
  have henv_le : genTBGEnvelope mu k 1 t 0 ≤ genTBGEnvelope mu k 1 tp 0 := by
    simp only [genTBGEnvelope_apply, one_mul]
    exact Real.rpow_le_rpow (hB.mu_pos t 0 le_rfl ht0).le
      (hB.antitone_t 0 le_rfl htp.le ht0 ht) hk.le
  have hV0_nn : 0 ≤ V0 := le_max_right _ _
  rw [hV0_eq] at hVt
  have hVt' : Vfun t ≤ b / k + V0 * genTBGEnvelope mu k 1 tp 0 := by nlinarith
  have hrhs_nn : 0 ≤ (2 / rho) * (b / k + V0 * genTBGEnvelope mu k 1 tp 0) :=
    mul_nonneg (by positivity)
      (le_trans (consensusLyapunovEnergy_nonneg hrho hbeta (x t - xStar) (w t - 0)) hVt')
  rw [Real.le_sqrt (norm_nonneg _) hrhs_nn]
  exact (norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - 0)).trans
    (mul_le_mul_of_nonneg_left hVt' (by positivity))

/-- Predefined-time `[0, t_p)` form of Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:1021`) for the
blowing-up TBG gain `A(t) = α / (t_p - t)` around an equilibrium `(xStar, 0)` with
`∇ f_i(xStar_i) = 0`. -/
theorem consensusOnIco_genSmooth_ivp_tbg [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {tp alpha varrho M Mtilde lam2 rho beta : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t)) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i)) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) * tp) :
    let k := alpha / (rho + 3 * beta) -
      (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) * tp
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) w0) 0
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
      (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) ∧
      (∀ t ∈ Set.Ico 0 tp,
        ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * (b * tp / k + ((tp - t) / tp) ^ k * V0))) ∧
      (∀ eps > 0, ∀ᶠ t in 𝓝[<] tp,
        ‖x t - xStar‖ < Real.sqrt ((2 / rho) * (b * tp / k)) + eps) := by
  intro k b V0
  obtain ⟨hA_pos, x, w, hinit, htraj, huniq, hzeroMean⟩ :=
    consensus_icoTBG_ivp_setup_of_genSmooth W htp halpha hA hf_loc hf hgrad_sub x0 w0 hinit_mean
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_genSmooth_dissip_on (Set.Ico 0 tp) hL hA_pos hvarrho
    hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean (isConsensusMASTrajectoryOnIco_iff.mp htraj)
    (fun t _ ↦ isConsensusMASEquilibrium_zero hL (A t) varrho hconsStar hgradStar)
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - 0)
  set k_ico : ℝ := alpha / (rho + 3 * beta) -
    (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) * tp
  have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
  have hU_nn : 0 ≤ consensusGenUpsilon2 rho beta M lam2 := by
    rw [consensusGenUpsilon2_apply]
    exact le_trans (by positivity : 0 ≤ beta * lam2 / 2) (le_max_right _ _)
  have hgron := lyapunov_icoTBG_gronwall htp hk (by positivity) (fun s hs ↦ (hV' s hs).1)
    (icoTBG_dissip_to_inv hA (by positivity)
      (fun t _ ↦ consensusLyapunovEnergy_nonneg hrho hbeta _ _)
      (fun t ht ↦ (hV' t ht).2))
  have hx_bound : ∀ t ∈ Set.Ico 0 tp,
      ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * (b * tp / k + ((tp - t) / tp) ^ k * V0)) :=
    fun t ht ↦ by
      have hts_pos : 0 < tp - t := sub_pos.mpr ht.2
      have hVt := hgron t ht
      have hV0_eq : max (Vfun 0) 0 = V0 := by simp only [V0, Vfun, hinit.1, hinit.2, sub_zero]
      rw [hV0_eq] at hVt
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      exact (norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - 0)).trans
        (mul_le_mul_of_nonneg_left hVt (by positivity))
  refine ⟨x, w, hinit, htraj, huniq, hzeroMean, hx_bound, fun eps heps ↦ ?_⟩
  have hIco_mem : Set.Ico 0 tp ∈ 𝓝[<] tp :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT htp) Set.Ioo_subset_Ico_self
  have hev_lt :=
    (icoTBG_sqrt_tendsto (tp := tp) (k := k) (V0 := V0) (rho := rho) (c :=
      b * tp / k) hk).eventually
    (gt_mem_nhds (by linarith : Real.sqrt ((2 / rho) * (b * tp / k)) <
      Real.sqrt ((2 / rho) * (b * tp / k)) + eps))
  filter_upwards [hIco_mem, hev_lt] with t ht hlt
  exact (hx_bound t ht).trans_lt hlt

end ConsensusLyapunovTheorems

section ConsensusWitness

private def p2Laplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma p2Laplacian_connected : ConnectedLaplacianData p2Laplacian.matrix := by
  have hmul : ∀ x : Fin 2 → ℝ,
      (p2Laplacian.matrix *ᵥ x) 0 = x 0 - x 1 ∧
      (p2Laplacian.matrix *ᵥ x) 1 = x 1 - x 0 := fun x ↦ by
    constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p2Laplacian] <;> ring
  have hsymm : p2Laplacian.matrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p2Laplacian]
  refine ⟨by decide, hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩,
    fun x ↦ ?_, ⟨2, 4, by norm_num, by norm_num, fun x hsum ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
    · have h0 : x 0 - x 1 = 0 := by simpa [(hmul x).1] using congrFun h 0
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · ext i; fin_cases i <;> simp [(hmul x).1, (hmul x).2, h 0 1]
  · simp only [Fin.sum_univ_two] at hsum
    simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]; nlinarith
  · simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 + x 1)]

private lemma p2Laplacian_apply {n : ℕ} (v : Fin 2 → AgentVec n) :
    graphLapApply p2Laplacian v 0 = v 0 - v 1 ∧
    graphLapApply p2Laplacian v 1 = v 1 - v 0 := by
  constructor <;> simp [graphLapApply_apply, Fin.sum_univ_two, p2Laplacian]

private lemma p2Laplacian_low {n : ℕ} (v : Fin 2 → AgentVec n) (hsum : ∑ i, v i = 0) :
    2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply p2Laplacian v i) := by
  have hv1 : v 1 = -v 0 := eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using hsum)
  have hl := p2Laplacian_apply v
  simp only [Fin.sum_univ_two, hl.1, hl.2, hv1, norm_neg, inner_sub_right, inner_add_right,
    inner_neg_left, inner_neg_right, neg_neg, sub_neg_eq_add, real_inner_self_eq_norm_sq]
  linarith

private lemma halfNormSq_sub_gradient {n : ℕ} (c z : AgentVec n) :
    gradient (fun y : AgentVec n ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) z = z - c := by
  have hg := ((TauCeti.hasGradientAt_norm_sq_sub c z).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).hasGradientAt
  simpa [smul_smul] using hg.gradient

private lemma halfNormSq_add_gradient {n : ℕ} (c z : AgentVec n) :
    gradient (fun y : AgentVec n ↦ (1 / 2 : ℝ) * ‖y + c‖ ^ 2) z = z + c := by
  rw [show (fun y : AgentVec n ↦ (1 / 2 : ℝ) * ‖y + c‖ ^ 2) =
    (fun y : AgentVec n ↦ (1 / 2 : ℝ) * ‖y - (-c)‖ ^ 2) by funext y; rw [sub_neg_eq_add]]
  rw [halfNormSq_sub_gradient, sub_neg_eq_add]

/-- Non-degenerate joint-hypothesis witness for `consensus_ivp_predefinedTime` (Theorem 4.9) on the
2-agent path graph `P₂` with non-affine strongly convex quadratic costs
`f 0 z = (1 / 2) ‖z - e₀‖²`, `f 1 z = (1 / 2) ‖z + e₀‖²`, nonzero initial state `x 0 ≠ xStar`, and
explicit positive parameters achieving predefined-time convergence at `tp = 1`, `ε = 1`. -/
theorem consensus_ivp_predefinedTime_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (A : ℝ → ℝ) (A0 varrho M lam2 rho beta tp eps : ℝ)
      (x w : ℝ → Fin 2 → AgentVec 1) (xStar wStar : Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      0 < A0 ∧ A0 = 100 ∧ (∀ t : ℝ, 0 ≤ t → A t = A0) ∧
      0 < varrho ∧ 0 < tp ∧ 0 < eps ∧
      0 < M ∧ (∀ i : Fin 2, IsMSmooth M (f i)) ∧
      0 < lam2 ∧
      (∀ z : Fin 2 → AgentVec 1, ∑ i, z i = 0 →
        lam2 * ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, inner ℝ (z i) (graphLapApply W z i)) ∧
      0 < rho ∧ 0 < beta ∧ rho * lam2 ≥ 1 / 2 ∧ beta * lam2 ≥ 1 / 2 ∧
      (∀ z : Fin 2 → AgentVec 1,
        ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0) ∧
      (∑ i : Fin 2, (x 0 i - xStar i) = 0) ∧
      IsConsensusMASEquilibrium W f A0 varrho xStar wStar ∧
      let k := A0 / (rho + 3 * beta) -
        2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta
      0 < k ∧
      Real.exp (-k * tp) *
          consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0 - wStar) ≤
        (rho / 2) * eps ^ 2 ∧
      x 0 ≠ xStar ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let e0 : AgentVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let f : Fin 2 → AgentVec 1 → ℝ := fun i z ↦
    if i = 0 then (1 / 2 : ℝ) * ‖z - e0‖ ^ 2 else (1 / 2 : ℝ) * ‖z + e0‖ ^ 2
  have hgrad0 : ∀ z : AgentVec 1, gradient (f 0) z = z - e0 := fun z ↦ by
    simpa [f] using halfNormSq_sub_gradient e0 z
  have hgrad1 : ∀ z : AgentVec 1, gradient (f 1) z = z + e0 := fun z ↦ by
    simpa [f, h10] using halfNormSq_add_gradient e0 z
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦ by
    rw [isMSmooth_iff]
    refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, hgrad0, one_mul]
        rw [show (z₁ - e0) - (z₂ - e0) = z₁ - z₂ by abel]
      · simp only [Fin.mk_one, hgrad1, one_mul]
        rw [show (z₁ + e0) - (z₂ + e0) = z₁ - z₂ by abel]
    · fin_cases i
      · have hfd :=
          ((TauCeti.hasGradientAt_norm_sq_sub e0 z).hasFDerivAt.const_mul
            (1 / 2 : ℝ)).differentiableAt
        simpa [f] using hfd
      · have hfd :=
          ((TauCeti.hasGradientAt_norm_sq_sub (-e0) z).hasFDerivAt.const_mul
            (1 / 2 : ℝ)).differentiableAt
        simpa [f, h10, sub_neg_eq_add] using hfd
  let xStar : Fin 2 → AgentVec 1 := 0
  let wStar : Fin 2 → AgentVec 1 := fun i ↦
    if i = 0 then (1 / 200 : ℝ) • e0 else -(1 / 200 : ℝ) • e0
  let x0 : Fin 2 → AgentVec 1 := fun i ↦ if i = 0 then e0 else -e0
  let w0 : Fin 2 → AgentVec 1 := 0
  have hgrad_sub : ∀ z : Fin 2 → AgentVec 1,
      ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0 := fun z hz ↦ by
    simp only [Fin.sum_univ_two, xStar, Pi.zero_apply, sub_zero] at hz
    simp only [Fin.sum_univ_two, hgrad0, hgrad1]
    rw [show (z 0 - e0) + (z 1 + e0) = z 0 + z 1 by abel, hz]
  have hinit_mean : ∑ i : Fin 2, (x0 i - xStar i) = 0 := by
    simp [Fin.sum_univ_two, x0, xStar]
  have heq : IsConsensusMASEquilibrium p2Laplacian f 100 1 xStar wStar := by
    rw [isConsensusMASEquilibrium_iff]
    have hLx := p2Laplacian_apply xStar; have hLw := p2Laplacian_apply wStar
    intro i; fin_cases i
    · refine ⟨?_, by rw [Fin.zero_eta, hLx.1]; simp [xStar]⟩
      rw [Fin.zero_eta, hgrad0, hLx.1, hLw.1]
      simp only [xStar, wStar, Pi.zero_apply, zero_sub, sub_self, sub_zero, h10, ↓reduceIte]
      module
    · refine ⟨?_, by rw [Fin.mk_one, hLx.2]; simp [xStar]⟩
      rw [Fin.mk_one, hgrad1, hLx.2, hLw.2]
      simp only [xStar, wStar, Pi.zero_apply, zero_add, sub_self, sub_zero, h10, ↓reduceIte]
      module
  have hU1 : consensusUpsilon1 1 1 1 2 = 9 / 4 := by rw [consensusUpsilon1_apply]; norm_num
  have hk_eq : (100 : ℝ) / (1 + 3 * 1) -
      2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1 = 41 / 2 := by rw [hU1]; norm_num
  have hk : 0 < (100 : ℝ) / (1 + 3 * 1) -
      2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1 := by rw [hk_eq]; norm_num
  have hV0_le : consensusLyapunovEnergy 1 1 (x0 - xStar) (w0 - wStar) ≤ 6 := by
    have hVb := (consensusLyapunovEnergy_bounds zero_lt_one zero_lt_one
      (x0 - xStar) (w0 - wStar)).2
    have hSx : ∑ i : Fin 2, ‖(x0 - xStar) i‖ ^ 2 = 2 := by
      simp only [Fin.sum_univ_two, Pi.sub_apply, x0, xStar, Pi.zero_apply, sub_zero,
        h10, ↓reduceIte, norm_neg, he0_norm]; norm_num
    have hSw : ∑ i : Fin 2, ‖consensusDisagree (w0 - wStar) i‖ ^ 2 ≤ 1 := by
      calc ∑ i : Fin 2, ‖consensusDisagree (w0 - wStar) i‖ ^ 2
          ≤ ∑ i : Fin 2, ‖(w0 - wStar) i‖ ^ 2 := sum_norm_sq_consensusDisagree_le _
        _ = (1 / 200 : ℝ) ^ 2 + (1 / 200 : ℝ) ^ 2 := by
            simp only [Fin.sum_univ_two, Pi.sub_apply, w0, wStar, Pi.zero_apply, zero_sub,
              h10, ↓reduceIte, norm_neg, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]; norm_num
        _ ≤ 1 := by norm_num
    linarith
  have htp_eps : Real.exp (-((100 : ℝ) / (1 + 3 * 1) -
        2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1) * 1) *
      consensusLyapunovEnergy 1 1 (x0 - xStar) (w0 - wStar) ≤ (1 / 2 : ℝ) * 1 ^ 2 := by
    rw [hk_eq]
    have hexp_ge : (43 / 2 : ℝ) ≤ Real.exp (41 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (41 / 2 : ℝ)]
    have hexp_le : Real.exp (-(41 / 2 : ℝ) * 1) ≤ 2 / 43 := by
      have hmul : Real.exp (-(41 / 2 : ℝ) * 1) * Real.exp (41 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (-(41 / 2 : ℝ) * 1) := Real.exp_pos _
      nlinarith
    have hpos : 0 ≤ Real.exp (-(41 / 2 : ℝ) * 1) := Real.exp_nonneg _
    nlinarith
  obtain ⟨x, w, hinit, htraj, _, hzeroMean, hdis, hopt⟩ :=
    consensus_ivp_predefinedTime p2Laplacian_connected (A := fun _ ↦ 100)
      (by norm_num : (0 : ℝ) < 100) (fun _ _ ↦ rfl) zero_lt_one hf
      (by norm_num : (0 : ℝ) < 2) p2Laplacian_low zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) hgrad_sub x0 w0 hinit_mean heq hk zero_lt_one zero_lt_one htp_eps
  have hx0_ne : x 0 ≠ xStar := by
    intro h0
    have h00 := congrFun h0 0
    rw [hinit.1] at h00
    have hnorm0 : ‖x0 0‖ = 0 := by rw [h00]; simp only [xStar, Pi.zero_apply, norm_zero]
    simp only [x0, ↓reduceIte, he0_norm] at hnorm0; norm_num at hnorm0
  have hinit_mean' : ∑ i : Fin 2, (x 0 i - xStar i) = 0 := by
    rw [hinit.1]; exact hinit_mean
  have htp_eps' : Real.exp (-((100 : ℝ) / (1 + 3 * 1) -
        2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1) * 1) *
      consensusLyapunovEnergy 1 1 (x 0 - xStar) (w 0 - wStar) ≤ (1 / 2 : ℝ) * 1 ^ 2 := by
    rw [hinit.1, hinit.2]; exact htp_eps
  exact ⟨p2Laplacian, f, fun _ ↦ 100, 100, 1, 1, 2, 1, 1, 1, 1, x, w, xStar, wStar,
    p2Laplacian_connected, by norm_num, rfl, fun _ _ ↦ rfl, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, hf, by norm_num, p2Laplacian_low, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hgrad_sub, hinit_mean', heq, hk, htp_eps', hx0_ne, htraj, hzeroMean, hdis, hopt⟩

/-- Non-degenerate joint-hypothesis witness for `consensus_ivp_predefinedTime_genTBG`
(Theorem 4.9) on `P₂` with the time-varying arctangent generalized TBG (`arctanTBGKernel`,
`arctanTBG0Deriv`), `tp = 1`, `α = 100`, `f i z = (1 / 2) ‖z‖²`, `x* = 0`, `w₀ = 0`,
`x₀ = (e₀, -e₀) ≠ x*`, and `ε = 1`. -/
theorem consensus_genTBG_ivp_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (A : ℝ → ℝ) (mu : ℝ → ℝ → ℝ) (mu0Deriv : ℝ → ℝ)
      (tp alpha varrho M lam2 rho beta eps : ℝ)
      (x w : ℝ → Fin 2 → AgentVec 1) (xStar : Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      IsGenTBGBoundB mu mu0Deriv tp ∧
      0 < tp ∧ 0 < alpha ∧ 0 < varrho ∧ 0 < eps ∧
      (∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t)) ∧
      0 < M ∧ (∀ i : Fin 2, IsMSmooth M (f i)) ∧
      0 < lam2 ∧
      (∀ v : Fin 2 → AgentVec 1, ∑ i, v i = 0 →
        lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i)) ∧
      0 < rho ∧ 0 < beta ∧ rho * lam2 ≥ 1 / 2 ∧ beta * lam2 ≥ 1 / 2 ∧
      IsConsensusFeasible xStar ∧
      (∀ i : Fin 2, gradient (f i) (xStar i) = 0) ∧
      (∀ z : Fin 2 → AgentVec 1,
        ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0) ∧
      (∑ i : Fin 2, (x 0 i - xStar i) = 0) ∧
      let k := alpha / (rho + 3 * beta) -
        2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta
      0 < k ∧
      genTBGEnvelope mu k 1 tp 0 *
          consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0) ≤
        (rho / 2) * eps ^ 2 ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      x 0 ≠ xStar ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let e0 : AgentVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ i : Fin 2, ∀ z : AgentVec 1, gradient (f i) z = z := fun _ z ↦ by
    simpa [f, sub_zero] using halfNormSq_sub_gradient (0 : AgentVec 1) z
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦ by
    rw [isMSmooth_iff]
    refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
    · rw [hgrad i z₁, hgrad i z₂, one_mul]
    · have hfd := ((TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul
          (1 / 2 : ℝ)).differentiableAt
      simpa [f, sub_zero] using hfd
  let xStar : Fin 2 → AgentVec 1 := 0
  let x0 : Fin 2 → AgentVec 1 := fun i ↦ if i = 0 then e0 else -e0
  let w0 : Fin 2 → AgentVec 1 := 0
  have hconsStar : IsConsensusFeasible xStar := isConsensusFeasible_iff.mpr fun _ _ ↦ rfl
  have hgradStar : ∀ i : Fin 2, gradient (f i) (xStar i) = 0 := fun i ↦ by
    simp [hgrad, xStar]
  have hgrad_sub : ∀ z : Fin 2 → AgentVec 1,
      ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0 := fun z hz ↦ by
    simpa [hgrad, xStar] using hz
  have hinit_mean : ∑ i : Fin 2, (x0 i - xStar i) = 0 := by
    simp [Fin.sum_univ_two, x0, xStar]
  have hB : IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv 1 :=
    isGenTBGBoundB_arctanTBGKernel zero_lt_one
  let A : ℝ → ℝ := fun t ↦ 100 * (arctanTBG0Deriv t / arctanTBGKernel 0 t)
  have hA : ∀ t : ℝ, 0 ≤ t → A t = 100 * (arctanTBG0Deriv t / arctanTBGKernel 0 t) :=
    fun _ _ ↦ rfl
  have hU1 : consensusUpsilon1 1 1 1 2 = 9 / 4 := by rw [consensusUpsilon1_apply]; norm_num
  have hk_eq : (100 : ℝ) / (1 + 3 * 1) -
      2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1 = 41 / 2 := by rw [hU1]; norm_num
  have hk : 0 < (100 : ℝ) / (1 + 3 * 1) -
      2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1 := by rw [hk_eq]; norm_num
  have htheta1_ge : (3 : ℝ) ≤ arctanTheta 1 := by
    rw [arctanTheta_def, Real.arctan_one]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have htheta_eq : (2 / Real.pi) * Real.exp 1 * (Real.pi / 2 + Real.pi / 4) =
        (3 / 2 : ℝ) * Real.exp 1 := by
      field_simp; ring
    rw [htheta_eq]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmu10_pos : 0 < arctanTBGKernel 1 0 := hB.mu_pos 1 0 le_rfl zero_le_one
  have hmu10_le : arctanTBGKernel 1 0 ≤ 1 / 3 := by
    rw [arctanTBGKernel_def, arctanTheta_zero]
    exact one_div_le_one_div_of_le (by norm_num) htheta1_ge
  have hmu10_rpow : (arctanTBGKernel 1 0) ^ (41 / 2 : ℝ) ≤ 1 / 9 := by
    have hpow_exp : (arctanTBGKernel 1 0) ^ (41 / 2 : ℝ) ≤ (arctanTBGKernel 1 0) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hmu10_pos (hmu10_le.trans (by norm_num)) (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow_exp
    have hsq : (arctanTBGKernel 1 0) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hmu10_pos.le hmu10_le 2
    linarith
  have hV0_le : consensusLyapunovEnergy 1 1 (x0 - xStar) w0 ≤ 4 := by
    have hVb := (consensusLyapunovEnergy_bounds zero_lt_one zero_lt_one (x0 - xStar) w0).2
    have hSx : ∑ i : Fin 2, ‖(x0 - xStar) i‖ ^ 2 = 2 := by
      simp only [Fin.sum_univ_two, Pi.sub_apply, x0, xStar, Pi.zero_apply, sub_zero,
        h10, ↓reduceIte, norm_neg, he0_norm]
      norm_num
    have hSw : ∑ i : Fin 2, ‖consensusDisagree w0 i‖ ^ 2 = 0 := by
      simp [w0, consensusDisagree_apply, consensusAvg_apply]
    linarith
  have htp_eps : genTBGEnvelope arctanTBGKernel ((100 : ℝ) / (1 + 3 * 1) -
        2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1) 1 1 0 *
      consensusLyapunovEnergy 1 1 (x0 - xStar) w0 ≤ (1 / 2 : ℝ) * 1 ^ 2 := by
    rw [hk_eq, genTBGEnvelope_apply, one_mul]
    have hV0_nn : 0 ≤ consensusLyapunovEnergy 1 1 (x0 - xStar) w0 :=
      consensusLyapunovEnergy_nonneg zero_lt_one zero_lt_one _ _
    have hpow_nn : 0 ≤ (arctanTBGKernel 1 0) ^ (41 / 2 : ℝ) :=
      Real.rpow_nonneg hmu10_pos.le _
    nlinarith
  obtain ⟨x, w, hinit, htraj, _, hzeroMean, hdis, hopt⟩ :=
    consensus_ivp_predefinedTime_genTBG p2Laplacian_connected zero_lt_one hB
      (by norm_num : (0 : ℝ) < 100) hA zero_lt_one hf (by norm_num : (0 : ℝ) < 2)
      p2Laplacian_low zero_lt_one zero_lt_one (by norm_num) (by norm_num) hgrad_sub
      x0 w0 hinit_mean hconsStar hgradStar hk zero_lt_one htp_eps
  have hx0_ne : x 0 ≠ xStar := by
    intro h0
    have h00 := congrFun h0 0
    rw [hinit.1] at h00
    have hnorm0 : ‖x0 0‖ = 0 := by rw [h00]; simp only [xStar, Pi.zero_apply, norm_zero]
    simp only [x0, ↓reduceIte, he0_norm] at hnorm0; norm_num at hnorm0
  have hinit_mean' : ∑ i : Fin 2, (x 0 i - xStar i) = 0 := by
    rw [hinit.1]; exact hinit_mean
  have htp_eps' : genTBGEnvelope arctanTBGKernel ((100 : ℝ) / (1 + 3 * 1) -
        2 * 1 * consensusUpsilon1 1 1 1 2 / min 1 1) 1 1 0 *
      consensusLyapunovEnergy 1 1 (x 0 - xStar) (w 0) ≤ (1 / 2 : ℝ) * 1 ^ 2 := by
    rw [hinit.1, hinit.2]; exact htp_eps
  exact ⟨p2Laplacian, f, A, arctanTBGKernel, arctanTBG0Deriv, 1, 100, 1, 1, 2, 1, 1, 1,
    x, w, xStar, p2Laplacian_connected, hB, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
    hA, zero_lt_one, hf, by norm_num, p2Laplacian_low, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hconsStar, hgradStar, hgrad_sub, hinit_mean', hk, htp_eps', htraj, hx0_ne,
    hzeroMean, hdis, hopt⟩

private noncomputable def g1D (x : ℝ) : ℝ :=
  if x ≤ -(1 / 10 : ℝ) then 50 * x ^ 2 - 90 * x - 9 / 2
  else if x ≤ (1 / 10 : ℝ) then 500 * x ^ 2
  else 50 * x ^ 2 + 90 * x - 9 / 2

private noncomputable def g1DDeriv (x : ℝ) : ℝ :=
  if x ≤ -(1 / 10 : ℝ) then 100 * x - 90
  else if x ≤ (1 / 10 : ℝ) then 1000 * x
  else 100 * x + 90

private lemma hasDerivAt_quad1D (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
    · ext s; simp [sq]
    · ring
  convert ((hsq.const_mul a).add ((hasDerivAt_id' t).const_mul b)).add_const c using 1
  ring

private lemma hasDerivAt_piecewise3 {fL fM fR fL' fM' fR' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdL : ∀ t, HasDerivAt fL (fL' t) t) (hdM : ∀ t, HasDerivAt fM (fM' t) t)
    (hdR : ∀ t, HasDerivAt fR (fR' t) t)
    (hLM : fL a = fM a) (hLM' : fL' a = fM' a) (hMR : fM b = fR b) (hMR' : fM' b = fR' b) :
    ∀ x : ℝ, HasDerivAt (fun s ↦ if s ≤ a then fL s else if s ≤ b then fM s else fR s)
      (if x ≤ a then fL' x else if x ≤ b then fM' x else fR' x) x := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ a then fL s else if s ≤ b then fM s else fR s
  have hgL : ∀ s ≤ a, g s = fL s := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hgM : ∀ s, a ≤ s → s ≤ b → g s = fM s := fun s hsa hsb ↦ by
    dsimp only [g]
    rcases eq_or_lt_of_le hsa with rfl | hlt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hLM]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsb h)]
  have hgR : ∀ s, b ≤ s → g s = fR s := fun s hbs ↦ by
    rcases eq_or_lt_of_le hbs with rfl | hlt
    · rw [hgM b hab.le le_rfl, hMR]
    · dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hab.trans hlt))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
  intro x
  by_cases h1 : x < a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1.le h]
    exact (hdL x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds h1) fun s hs ↦ hgL s (le_of_lt hs))
  · push Not at h1
    rcases eq_or_lt_of_le h1 with rfl | h1gt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hLw : HasDerivWithinAt g (fL' a) (Set.Iic a) a :=
        (hdL a).hasDerivWithinAt.congr hgL (hgL a le_rfl)
      have hRw : HasDerivWithinAt g (fL' a) (Set.Icc a b) a := by
        rw [hLM']
        exact (hdM a).hasDerivWithinAt.congr (fun s hs ↦ hgM s hs.1 hs.2) (hgM a le_rfl hab.le)
      have hunion : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
        ext s; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
        exact ⟨by rintro (h | ⟨_, h⟩) <;> linarith, fun h ↦
          by by_cases hs : s ≤ a <;> [exact Or.inl hs; exact Or.inr ⟨by linarith, h⟩]⟩
      exact (hLw.union hRw).hasDerivAt (by rw [hunion]; exact Iic_mem_nhds hab)
    · by_cases h2 : x < b
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h1gt)),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2.le h)]
        exact (hdM x).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h1gt h2) fun s hs ↦ hgM s hs.1.le hs.2.le)
      · push Not at h2
        rcases eq_or_lt_of_le h2 with rfl | h2gt
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hab)),
            ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
          have hLw : HasDerivWithinAt g (fM' b) (Set.Icc a b) b :=
            (hdM b).hasDerivWithinAt.congr (fun s hs ↦ hgM s hs.1 hs.2) (hgM b hab.le le_rfl)
          have hRw : HasDerivWithinAt g (fM' b) (Set.Ici b) b := by
            rw [hMR']
            exact (hdR b).hasDerivWithinAt.congr hgR (hgR b le_rfl)
          have hunion : Set.Icc a b ∪ Set.Ici b = Set.Ici a := by
            ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
            exact ⟨by rintro (⟨h, _⟩ | h) <;> linarith, fun h ↦
              by by_cases hs : s ≤ b <;> [exact Or.inl ⟨h, hs⟩; exact Or.inr (by linarith)]⟩
          exact (hLw.union hRw).hasDerivAt (by rw [hunion]; exact Ici_mem_nhds hab)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hab.trans h2gt))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h2gt))]
          exact (hdR x).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h2gt) fun s hs ↦ hgR s (le_of_lt hs))

private lemma hasDerivAt_g1D (x : ℝ) : HasDerivAt g1D (g1DDeriv x) x := by
  unfold g1D g1DDeriv
  have hdL : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 50 * s ^ 2 - 90 * s - 9 / 2) (100 * t - 90) t :=
    fun t ↦ by
      convert hasDerivAt_quad1D 50 (-90) (-9 / 2) t using 1
      · ext s; ring
      · ring
  have hdM : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 500 * s ^ 2) (1000 * t) t := fun t ↦ by
    convert hasDerivAt_quad1D 500 0 0 t using 1
    · ext s; ring
    · ring
  have hdR : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 50 * s ^ 2 + 90 * s - 9 / 2) (100 * t + 90) t :=
    fun t ↦ by
      convert hasDerivAt_quad1D 50 90 (-9 / 2) t using 1
      · ext s; ring
      · ring
  exact hasDerivAt_piecewise3 (by norm_num : -(1 / 10 : ℝ) < 1 / 10)
    hdL hdM hdR (by norm_num) (by norm_num) (by norm_num) (by norm_num) x

private lemma g1D_gradient (z : AgentVec 1) :
    gradient (fun w : AgentVec 1 ↦ g1D (w 0)) z = EuclideanSpace.single 0 (g1DDeriv (z 0)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : AgentVec 1 →L[ℝ] ℝ :=
    { toFun := fun w ↦ w 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) }
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (g1DDeriv (z 0))).comp p0 =
      InnerProductSpace.toDual ℝ (AgentVec 1) (EuclideanSpace.single 0 (g1DDeriv (z 0))) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      conj_trivial]
    rw [mul_comm]; rfl
  rw [← hlin]
  exact (hasDerivAt_g1D (z 0)).hasFDerivAt.comp z p0.hasFDerivAt

private lemma g1DDeriv_dev (x : ℝ) : |g1DDeriv x - 100 * x| ≤ 90 := by
  rw [abs_le]
  by_cases h1 : x ≤ -(1 / 10 : ℝ)
  · simp only [g1DDeriv, h1, ↓reduceIte]; constructor <;> linarith
  · by_cases h2 : x ≤ (1 / 10 : ℝ)
    · simp only [g1DDeriv, h1, ↓reduceIte, h2]; constructor <;> linarith
    · simp only [g1DDeriv, h1, ↓reduceIte, h2]; constructor <;> linarith

private lemma g1DDeriv_eq_max_min (x : ℝ) :
    g1DDeriv x = max (100 * x - 90) (min (1000 * x) (100 * x + 90)) := by
  by_cases h1 : x ≤ -(1 / 10 : ℝ)
  · simp only [g1DDeriv, h1, ↓reduceIte]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · by_cases h2 : x ≤ (1 / 10 : ℝ)
    · simp only [g1DDeriv, h1, ↓reduceIte, h2]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · simp only [g1DDeriv, h1, ↓reduceIte, h2]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma g1DDeriv_abs_sub_bounds (t s : ℝ) :
    |g1DDeriv t - g1DDeriv s| ≤ 1000 * |t - s| ∧
      |g1DDeriv t - g1DDeriv s| ≤ 100 * |t - s| + 200 := by
  refine ⟨?_, ?_⟩
  · rw [g1DDeriv_eq_max_min t, g1DDeriv_eq_max_min s]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [show (100 * t - 90) - (100 * s - 90) = 100 * (t - s) by ring,
        abs_mul, abs_of_pos (by norm_num)]
      nlinarith [abs_nonneg (t - s)]
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      · rw [show (100 * t + 90) - (100 * s + 90) = 100 * (t - s) by ring,
          abs_mul, abs_of_pos (by norm_num)]
        nlinarith [abs_nonneg (t - s)]
  · have h1 := g1DDeriv_dev t; have h2 := g1DDeriv_dev s
    have htri : |g1DDeriv t - g1DDeriv s| ≤
        |g1DDeriv t - 100 * t| + |g1DDeriv s - 100 * s| + |100 * t - 100 * s| := by
      calc |g1DDeriv t - g1DDeriv s|
          = |(g1DDeriv t - 100 * t) - (g1DDeriv s - 100 * s) + (100 * t - 100 * s)| := by ring_nf
        _ ≤ |(g1DDeriv t - 100 * t) - (g1DDeriv s - 100 * s)| + |100 * t - 100 * s| :=
              abs_add_le _ _
        _ ≤ |g1DDeriv t - 100 * t| + |g1DDeriv s - 100 * s| + |100 * t - 100 * s| := by
              have hsub : |(g1DDeriv t - 100 * t) - (g1DDeriv s - 100 * s)| ≤
                  |g1DDeriv t - 100 * t| + |g1DDeriv s - 100 * s| := by
                calc |(g1DDeriv t - 100 * t) - (g1DDeriv s - 100 * s)|
                    = |(g1DDeriv t - 100 * t) + -(g1DDeriv s - 100 * s)| := by rw [sub_eq_add_neg]
                  _ ≤ |g1DDeriv t - 100 * t| + |-(g1DDeriv s - 100 * s)| := abs_add_le _ _
                  _ = |g1DDeriv t - 100 * t| + |g1DDeriv s - 100 * s| := by rw [abs_neg]
              linarith
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at htri
    linarith

private lemma g1D_norm_sub_le (z₁ z₂ : AgentVec 1) : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
  simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0

private lemma g1D_grad_sub_norm (z₁ z₂ : AgentVec 1) :
    ‖gradient (fun w : AgentVec 1 ↦ g1D (w 0)) z₁ -
      gradient (fun w : AgentVec 1 ↦ g1D (w 0)) z₂‖ =
    |g1DDeriv (z₁ 0) - g1DDeriv (z₂ 0)| := by
  rw [g1D_gradient z₁, g1D_gradient z₂]
  have hsub : EuclideanSpace.single (0 : Fin 1) (g1DDeriv (z₁ 0)) -
      EuclideanSpace.single 0 (g1DDeriv (z₂ 0)) =
      PiLp.single 2 (0 : Fin 1) (g1DDeriv (z₁ 0) - g1DDeriv (z₂ 0)) := by
    ext k; fin_cases k; simp
  rw [hsub, PiLp.norm_single, Real.norm_eq_abs]

private lemma g1D_isMSmooth : IsMSmooth 1000 (fun w : AgentVec 1 ↦ g1D (w 0)) := by
  rw [isMSmooth_iff]
  refine ⟨by norm_num, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · rw [g1D_grad_sub_norm]
    exact (g1DDeriv_abs_sub_bounds (z₁ 0) (z₂ 0)).1.trans
      (mul_le_mul_of_nonneg_left (g1D_norm_sub_le z₁ z₂) (by norm_num))
  · let p0 : AgentVec 1 →L[ℝ] ℝ :=
      { toFun := fun w ↦ w 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) }
    exact ((hasDerivAt_g1D (z 0)).hasFDerivAt.comp z p0.hasFDerivAt).differentiableAt

private lemma g1D_isGenSmooth : IsGenSmooth 100 200 (fun w : AgentVec 1 ↦ g1D (w 0)) := by
  rw [isGenSmooth_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun z₁ z₂ ↦ ?_,
    g1D_isMSmooth.differentiable, g1D_isMSmooth.continuous_grad⟩
  rw [g1D_grad_sub_norm]
  linarith [(g1DDeriv_abs_sub_bounds (z₁ 0) (z₂ 0)).2, g1D_norm_sub_le z₁ z₂]

/-- Non-degenerate joint-hypothesis witness for
`consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv` (Theorem 4.12) on `P₂` with
`n = 1` and the `C¹` piecewise quadratic/linear cost `g1D` (`M = 100 < L = 1000`,
`Mtilde = 200 > 0`), `A0 = 150000`, `ϱ = ρ = β = t_p = 1`, `x* = w* = 0`, and `x 0 ≠ 0`. -/
theorem consensus_genSmooth_ivp_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (A : ℝ → ℝ) (A0 varrho L M Mtilde lam2 rho beta tp : ℝ)
      (x w : ℝ → Fin 2 → AgentVec 1) (xStar wStar : Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      0 < A0 ∧ (∀ t : ℝ, 0 ≤ t → A t = A0) ∧ 0 < varrho ∧
      0 < M ∧ M < L ∧ 0 < Mtilde ∧
      (∀ i : Fin 2, HasLocallyLipschitzGrad (f i)) ∧
      (∀ i : Fin 2, IsMSmooth L (f i)) ∧
      (∀ i : Fin 2, IsGenSmooth M Mtilde (f i)) ∧
      0 < lam2 ∧
      (∀ v : Fin 2 → AgentVec 1, ∑ i, v i = 0 →
        lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i)) ∧
      0 < rho ∧ 0 < beta ∧ rho * lam2 ≥ 1 / 2 ∧ beta * lam2 ≥ 1 / 2 ∧ 0 < tp ∧
      (∀ z : Fin 2 → AgentVec 1,
        ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0) ∧
      IsConsensusMASEquilibrium W f A0 varrho xStar wStar ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      x 0 ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      let k := A0 / (rho + 3 * beta) -
        2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta
      let b := (Fintype.card (Fin 2) : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
        (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
      let V0 := max (consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0 - wStar)) 0
      0 < k ∧
      AchievesPredefinedTimeNeighborhoodConv x xStar tp
        (Real.sqrt ((2 / rho) * (b / k + V0 * Real.exp (-k * tp)))) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ g1D (z 0)
  let xStar : Fin 2 → AgentVec 1 := 0; let wStar : Fin 2 → AgentVec 1 := 0
  let x0 : Fin 2 → AgentVec 1 := fun i ↦
    if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
  let w0 : Fin 2 → AgentVec 1 := 0
  have hodd : ∀ t : ℝ, g1DDeriv (-t) = -g1DDeriv t := fun t ↦ by
    unfold g1DDeriv; split_ifs <;> linarith
  have hgrad_sub : ∀ z : Fin 2 → AgentVec 1,
      ∑ i : Fin 2, (z i - xStar i) = 0 → ∑ i : Fin 2, gradient (f i) (z i) = 0 := fun z hz ↦ by
    simp only [Fin.sum_univ_two, xStar, Pi.zero_apply, sub_zero] at hz
    have hz1 : z 1 = -z 0 := eq_neg_of_add_eq_zero_right hz
    have hz1_0 : (z 1) 0 = -(z 0) 0 := by simp [hz1]
    simp only [Fin.sum_univ_two, f, g1D_gradient, hz1_0, hodd]
    ext k; fin_cases k; simp
  have hinit_mean : ∑ i : Fin 2, (x0 i - xStar i) = 0 := by
    simp only [Fin.sum_univ_two, x0, xStar, Pi.zero_apply, sub_zero, ↓reduceIte, h10]
    ext k; fin_cases k; simp
  have hg0 : g1DDeriv 0 = 0 := by
    have h1 : ¬((0 : ℝ) ≤ -(1 / 10 : ℝ)) := by norm_num
    have h2 : (0 : ℝ) ≤ (1 / 10 : ℝ) := by norm_num
    simp only [g1DDeriv, h1, ↓reduceIte, h2, mul_zero]
  have heq : IsConsensusMASEquilibrium p2Laplacian f 150000 1 xStar wStar := by
    refine isConsensusMASEquilibrium_zero p2Laplacian_connected 150000 1
      (isConsensusFeasible_iff.mpr fun _ _ ↦ rfl) fun i ↦ ?_
    simp only [f, xStar, Pi.zero_apply, PiLp.zero_apply, g1D_gradient, hg0]
    ext k; fin_cases k; simp
  have hU2 : consensusGenUpsilon2 1 1 100 2 = 15002 := by rw [consensusGenUpsilon2_apply]; norm_num
  have hk : 0 < (150000 : ℝ) / (1 + 3 * 1) -
      2 * 1 * consensusGenUpsilon2 1 1 100 2 / min 1 1 := by rw [hU2]; norm_num
  obtain ⟨x, w, hinit, htraj, _, hzeroMean, hconv⟩ :=
    consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv p2Laplacian_connected
      (A := fun _ ↦ 150000) (by norm_num : (0 : ℝ) < 150000) (fun _ _ ↦ rfl) zero_lt_one
      (fun _ ↦ g1D_isMSmooth.hasLocallyLipschitzGrad) (fun _ ↦ g1D_isGenSmooth)
      (by norm_num : (0 : ℝ) < 2) p2Laplacian_low zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) hgrad_sub x0 w0 hinit_mean heq zero_lt_one hk
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : Fin 2 → AgentVec 1 ↦ ‖v 0‖) h0
    rw [hinit.1] at h00
    simp only [x0, ↓reduceIte, Pi.zero_apply, norm_zero] at h00
    have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    linarith
  rw [← hinit.1, ← hinit.2] at hconv
  exact ⟨p2Laplacian, f, fun _ ↦ 150000, 150000, 1, 1000, 100, 200, 2, 1, 1, 1,
    x, w, xStar, wStar, p2Laplacian_connected, by norm_num, fun _ _ ↦ rfl, zero_lt_one,
    by norm_num, by norm_num, by norm_num, fun _ ↦ g1D_isMSmooth.hasLocallyLipschitzGrad,
    fun _ ↦ g1D_isMSmooth, fun _ ↦ g1D_isGenSmooth, by norm_num, p2Laplacian_low, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, zero_lt_one, hgrad_sub, heq, htraj, hx0_ne, hzeroMean,
    hk, hconv⟩

end ConsensusWitness

end Papers.arxiv_2409_03188
