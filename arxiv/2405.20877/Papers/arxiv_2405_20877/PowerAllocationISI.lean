module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v1),
   https://arxiv.org/abs/2405.20877v1, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.PowerAllocation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Power Allocation Under Intersymbol Interference (Problem P2)

This module formalizes Section III-B Problem (P2) of `arXiv:2405.20877v1` under standard Lean
axioms: the Lagrangian, Karush-Kuhn-Tucker (KKT) optimality conditions, optimal transmit policy,
reduced threshold subproblems, admissible receiver-gain set, and global optimality under
intersymbol interference (ISI) via `effectiveISIMoment` and `otaMSEISI_eq_otaMSENoISI`, together
with a genuine-carrier counterexample to the literal complementary slackness factor printed in
Eq..

## Main declarations

- `lagrangianP2`, `hasDerivAt_lagrangianP2_a`, `hasDerivAt_lagrangianP2_b`, `IsKKTP2`,
  `isKKTP2_iff_isKKTP1`: Lagrangian, exact partial derivatives, and KKT conditions for Problem
  (P2).
- `optPowerPolicyISI`, `subProblemMSEISI`, `candReceiverGainISI`, `IsAdmissibleIndexISI`,
  `thresholdPolicyISI`, `effectiveISIMoment_pos`, `otaMSEISI_optPowerPolicy_le`,
  `isKKTP2_iff_optPowerPolicyISI`, `exists_globalMin_p2`: closed-form optimal transmit policy,
  reduced subproblem minimization, and global optimality theorem for Problem (P2).
- `p2_witness_interior`, `literal_kkt_slackness_isi_counterexample`: non-vacuity witness for
  Problem (P2) and genuine-carrier counterexample refuting the literal `\mathcal{L}^{\mathrm{ISI}}`
  factor in Eq..

## Source correspondence

Formalized from `arXiv:2405.20877v1` (`Final.tex`):
- Section III-B (Problem P2): Eqs. (30)–(39) (`\label{eq:optWithISI}`–`\label{eq:criticalISI}`).

## Formalization Notes

In Eq. (32) of Section III-B (`Final.tex` lines 366–371), the source
prints the complementary slackness condition as
`\lambda^{\mathrm{ISI}}_k \mathcal{L}^{\mathrm{ISI}} (b_k - \sqrt{P}) = 0` and asserts that
together with stationarity this equivalently yields Eq. (33). Because of the
extra `\mathcal{L}^{\mathrm{ISI}}` factor, any stationary interior point where
`\mathcal{L}^{\mathrm{ISI}} = 0` satisfies literal Eq. (32) while
violating Eq. (33) and global optimality
(`literal_kkt_slackness_isi_counterexample`). `IsKKTP2` uses the standard complementary slackness
condition `\lambda^{\mathrm{ISI}}_k (b_k - \sqrt{P}) = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_20877

/-! ### Problem (P2): Lagrangian, KKT Conditions, and Global Optimality under ISI -/

/-- Lagrangian for the ISI OTA MSE minimization problem (P2) with per-device multipliers
`lam : Fin K → ℝ` attached to the peak amplitude constraints `b k ≤ √P`. -/
def lagrangianP2 {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) : ℝ :=
  otaMSEISI halfMu checkEps tildeEps σSq h a b + ∑ k : Fin K, lam k * (b k - Real.sqrt P)

/-- Unfolding identity for `lagrangianP2`. -/
theorem lagrangianP2_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) :
    lagrangianP2 halfMu P checkEps tildeEps σSq h a b lam =
      otaMSEISI halfMu checkEps tildeEps σSq h a b +
        ∑ k : Fin K, lam k * (b k - Real.sqrt P) := by rfl

/-- Reduction of the Problem (P2) Lagrangian to `lagrangianP1` via `effectiveISIMoment`. -/
theorem lagrangianP2_eq_lagrangianP1 {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) :
    lagrangianP2 halfMu P checkEps tildeEps σSq h a b lam =
      lagrangianP1 P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a b lam := by
  rw [lagrangianP2_def, lagrangianP1_def, otaMSEISI_eq_otaMSENoISI]

/-- Exact derivative of the Problem (P2) Lagrangian with respect to receiver gain `a`. -/
theorem hasDerivAt_lagrangianP2_a {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) :
    HasDerivAt (fun a' ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a' b lam)
      (2 * (a * ((∑ k : Fin K, (b k * h k) ^ 2 * effectiveISIMoment halfMu tildeEps) + σSq) -
        ∑ k : Fin K, b k * h k * checkEps)) a := by
  have hFun : (fun a' ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a' b lam) =
      fun a' ↦ lagrangianP1 P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a' b lam :=
    funext fun a' ↦ lagrangianP2_eq_lagrangianP1 halfMu P checkEps tildeEps σSq h a' b lam
  rw [hFun]
  exact hasDerivAt_lagrangianP1_a P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a b lam

/-- Exact derivative of the Problem (P2) Lagrangian with respect to coordinate `b k`. -/
theorem hasDerivAt_lagrangianP2_b {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) (k : Fin K) :
    HasDerivAt
      (fun bk ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a (Function.update b k bk) lam)
      (2 * a ^ 2 * (h k) ^ 2 * effectiveISIMoment halfMu tildeEps * b k -
        2 * a * h k * checkEps + lam k) (b k) := by
  have hFun : (fun bk ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a
        (Function.update b k bk) lam) = fun bk ↦ lagrangianP1 P checkEps
          (effectiveISIMoment halfMu tildeEps) σSq h a (Function.update b k bk) lam :=
    funext fun bk ↦ lagrangianP2_eq_lagrangianP1 halfMu P checkEps tildeEps σSq h a _ lam
  rw [hFun]
  exact hasDerivAt_lagrangianP1_b P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a b lam k

/-- Karush-Kuhn-Tucker (KKT) optimality conditions for Problem (P2), using the standard
complementary slackness condition `lam k * (b k - √P) = 0`. -/
def IsKKTP2 {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) : Prop :=
  (∀ k, b k ≤ Real.sqrt P) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k * (b k - Real.sqrt P) = 0) ∧
  deriv (fun a' ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a' b lam) a = 0 ∧
  ∀ k, deriv (fun bk ↦
    lagrangianP2 halfMu P checkEps tildeEps σSq h a (Function.update b k bk) lam) (b k) = 0

/-- Unfolding equivalence for `IsKKTP2`. -/
theorem isKKTP2_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) :
    IsKKTP2 halfMu P checkEps tildeEps σSq h a b lam ↔
      (∀ k, b k ≤ Real.sqrt P) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k * (b k - Real.sqrt P) = 0) ∧
      deriv (fun a' ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a' b lam) a = 0 ∧
      ∀ k, deriv (fun bk ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a
        (Function.update b k bk) lam) (b k) = 0 := by rfl

/-- Equivalence between `IsKKTP2` and `IsKKTP1` with `effectiveISIMoment halfMu tildeEps`. -/
theorem isKKTP2_iff_isKKTP1 {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b lam : Fin K → ℝ) :
    IsKKTP2 halfMu P checkEps tildeEps σSq h a b lam ↔
      IsKKTP1 P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a b lam := by
  have hFunA : (fun a' ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a' b lam) =
      fun a' ↦ lagrangianP1 P checkEps (effectiveISIMoment halfMu tildeEps) σSq h a' b lam :=
    funext fun a' ↦ lagrangianP2_eq_lagrangianP1 halfMu P checkEps tildeEps σSq h a' b lam
  have hFunB : ∀ k, (fun bk ↦ lagrangianP2 halfMu P checkEps tildeEps σSq h a
        (Function.update b k bk) lam) = fun bk ↦ lagrangianP1 P checkEps
          (effectiveISIMoment halfMu tildeEps) σSq h a (Function.update b k bk) lam :=
    fun k ↦ funext fun bk ↦ lagrangianP2_eq_lagrangianP1 halfMu P checkEps tildeEps σSq h a _ lam
  rw [isKKTP2_def, isKKTP1_def, hFunA]; simp_rw [hFunB]

/-- Closed-form optimal transmit equalization policy under ISI using `effectiveISIMoment`. -/
def optPowerPolicyISI {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (a : ℝ)
    (h : Fin K → ℝ) (k : Fin K) : ℝ :=
  optPowerPolicy P checkEps (effectiveISIMoment halfMu tildeEps) a h k

/-- Reduction of `optPowerPolicyISI` to `optPowerPolicy`. -/
theorem optPowerPolicyISI_eq_optPowerPolicy {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (a : ℝ) (h : Fin K → ℝ) :
    optPowerPolicyISI halfMu P checkEps tildeEps a h =
      optPowerPolicy P checkEps (effectiveISIMoment halfMu tildeEps) a h := by rfl

/-- Unfolding identity for `optPowerPolicyISI`. -/
theorem optPowerPolicyISI_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (a : ℝ) (h : Fin K → ℝ) :
    optPowerPolicyISI halfMu P checkEps tildeEps a h =
      fun k ↦ min (Real.sqrt P)
        (checkEps / (a * h k * effectiveISIMoment halfMu tildeEps)) := by
  rw [optPowerPolicyISI_eq_optPowerPolicy, optPowerPolicy_def]

/-- Evaluation of `optPowerPolicyISI` at device `k`. -/
@[simp]
theorem optPowerPolicyISI_apply {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (a : ℝ) (h : Fin K → ℝ) (k : Fin K) :
    optPowerPolicyISI halfMu P checkEps tildeEps a h k =
      min (Real.sqrt P) (checkEps / (a * h k * effectiveISIMoment halfMu tildeEps)) := by
  rw [optPowerPolicyISI, optPowerPolicy_apply]

/-- Reduced subproblem MSE objective under ISI when the first `i` devices transmit at `√P`. -/
def subProblemMSEISI {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (i : ℕ) (a : ℝ) : ℝ :=
  subProblemMSE P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i a

/-- Reduction of `subProblemMSEISI` to `subProblemMSE`. -/
theorem subProblemMSEISI_eq_subProblemMSE {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) (a : ℝ) :
    subProblemMSEISI halfMu P checkEps tildeEps σSq h i a =
      subProblemMSE P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i a := by rfl

/-- Unfolding identity for `subProblemMSEISI`. -/
theorem subProblemMSEISI_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) (a : ℝ) :
    subProblemMSEISI halfMu P checkEps tildeEps σSq h i a =
      a ^ 2 * ((∑ k : Fin K with k.1 < i,
          P * (h k) ^ 2 * effectiveISIMoment halfMu tildeEps) + σSq) -
        2 * a * (∑ k : Fin K with k.1 < i, Real.sqrt P * h k * checkEps) +
        (∑ k : Fin K with i ≤ k.1, (1 - checkEps ^ 2 / effectiveISIMoment halfMu tildeEps)) +
        (i : ℝ) := by
  rw [subProblemMSEISI_eq_subProblemMSE, subProblemMSE_def]

/-- Candidate optimal receiver gain `a_i` for the `i`-th reduced subproblem under ISI. -/
def candReceiverGainISI {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) : ℝ :=
  candReceiverGain P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i

/-- Reduction of `candReceiverGainISI` to `candReceiverGain`. -/
theorem candReceiverGainISI_eq_candReceiverGain {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    candReceiverGainISI halfMu P checkEps tildeEps σSq h i =
      candReceiverGain P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i := by rfl

/-- Unfolding identity for `candReceiverGainISI`. -/
theorem candReceiverGainISI_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    candReceiverGainISI halfMu P checkEps tildeEps σSq h i =
      (Real.sqrt P * checkEps * ∑ k : Fin K with k.1 < i, h k) /
        (P * effectiveISIMoment halfMu tildeEps *
          (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq) := by
  rw [candReceiverGainISI_eq_candReceiverGain, candReceiverGain_def]

/-- Admissibility predicate for threshold index `i` under ISI. -/
def IsAdmissibleIndexISI {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) : Prop :=
  IsAdmissibleIndex P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i

/-- Reduction of `IsAdmissibleIndexISI` to `IsAdmissibleIndex`. -/
theorem isAdmissibleIndexISI_iff_isAdmissibleIndex {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ)
    (tildeEps : ℤ → ℝ) (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    IsAdmissibleIndexISI halfMu P checkEps tildeEps σSq h i ↔
      IsAdmissibleIndex P checkEps (effectiveISIMoment halfMu tildeEps) σSq h i := by rfl

/-- Unfolding equivalence for `IsAdmissibleIndexISI`. -/
theorem isAdmissibleIndexISI_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    IsAdmissibleIndexISI halfMu P checkEps tildeEps σSq h i ↔
      1 ≤ i ∧ i ≤ K ∧ ∀ hi : i < K,
        checkEps / (Real.sqrt P * h ⟨i, hi⟩ * effectiveISIMoment halfMu tildeEps) ≤
          candReceiverGainISI halfMu P checkEps tildeEps σSq h i := by
  rw [isAdmissibleIndexISI_iff_isAdmissibleIndex, isAdmissibleIndex_def,
    candReceiverGainISI_eq_candReceiverGain]

/-- Threshold transmit policy under ISI assigning `√P` to `k < i` and inverse-channel
equalization to `k ≥ i`. -/
def thresholdPolicyISI {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ) (a : ℝ)
    (h : Fin K → ℝ) (i : ℕ) (k : Fin K) : ℝ :=
  thresholdPolicy P checkEps (effectiveISIMoment halfMu tildeEps) a h i k

/-- Unfolding identity for `thresholdPolicyISI`. -/
theorem thresholdPolicyISI_def {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (a : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    thresholdPolicyISI halfMu P checkEps tildeEps a h i =
      fun k ↦ if k.1 < i then Real.sqrt P
        else checkEps / (a * h k * effectiveISIMoment halfMu tildeEps) := by
  have hEq : thresholdPolicyISI halfMu P checkEps tildeEps a h i =
      thresholdPolicy P checkEps (effectiveISIMoment halfMu tildeEps) a h i := rfl
  rw [hEq, thresholdPolicy_def]

/-- Evaluation of `thresholdPolicyISI` at device `k`. -/
@[simp]
theorem thresholdPolicyISI_apply {K : ℕ} (halfMu : ℕ) (P checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (a : ℝ) (h : Fin K → ℝ) (i : ℕ) (k : Fin K) :
    thresholdPolicyISI halfMu P checkEps tildeEps a h i k =
      if k.1 < i then Real.sqrt P
      else checkEps / (a * h k * effectiveISIMoment halfMu tildeEps) := by
  rw [thresholdPolicyISI, thresholdPolicy_apply]

/-- Positivity of `effectiveISIMoment` when `tildeEps 0 > 0` and `tildeEps q ≥ 0` on
`[-halfMu, halfMu]`. -/
theorem effectiveISIMoment_pos {halfMu : ℕ} {tildeEps : ℤ → ℝ} (h0 : 0 < tildeEps 0)
    (hNonneg : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ), 0 ≤ tildeEps q) :
    0 < effectiveISIMoment halfMu tildeEps := by
  rw [effectiveISIMoment_def]
  exact Finset.sum_pos' hNonneg ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩

/-- For `a > 0` and positive effective ISI moment, `optPowerPolicyISI` achieves no larger ISI
OTA MSE than any transmit vector `b` satisfying `∀ k, |b k| ≤ √P`. -/
theorem otaMSEISI_optPowerPolicy_le {K halfMu : ℕ} {P checkEps σSq a : ℝ}
    {tildeEps : ℤ → ℝ} {h b : Fin K → ℝ} (ha : 0 < a)
    (hEff : 0 < effectiveISIMoment halfMu tildeEps) (hh : ∀ k, 0 < h k)
    (hb : ∀ k, |b k| ≤ Real.sqrt P) :
    otaMSEISI halfMu checkEps tildeEps σSq h a
        (optPowerPolicyISI halfMu P checkEps tildeEps a h) ≤
      otaMSEISI halfMu checkEps tildeEps σSq h a b := by
  rw [otaMSEISI_eq_otaMSENoISI, otaMSEISI_eq_otaMSENoISI, optPowerPolicyISI_eq_optPowerPolicy]
  exact otaMSENoISI_optPowerPolicy_le ha hEff hh hb

/-- Characterization of Problem (P2) KKT points for `a > 0`. -/
theorem isKKTP2_iff_optPowerPolicyISI {K halfMu : ℕ} {P checkEps σSq a : ℝ}
    {tildeEps : ℤ → ℝ} {h b : Fin K → ℝ}
    (ha : 0 < a) (hEff : 0 < effectiveISIMoment halfMu tildeEps) (hh : ∀ k, 0 < h k) :
    (∃ lam, IsKKTP2 halfMu P checkEps tildeEps σSq h a b lam) ↔
      b = optPowerPolicyISI halfMu P checkEps tildeEps a h ∧
        a * ((∑ k : Fin K, (b k * h k) ^ 2 * effectiveISIMoment halfMu tildeEps) + σSq) =
          ∑ k : Fin K, b k * h k * checkEps := by
  simp_rw [isKKTP2_iff_isKKTP1]; rw [optPowerPolicyISI_eq_optPowerPolicy]
  exact isKKTP1_iff_optPowerPolicy ha hEff hh

/-- Global optimality theorem for Problem (P2) under ISI, reduced directly from Problem (P1) via
`otaMSEISI_eq_otaMSENoISI`. -/
theorem exists_globalMin_p2 {K halfMu : ℕ} {P checkEps σSq : ℝ} {tildeEps : ℤ → ℝ}
    {h : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hCheck : 0 < checkEps)
    (hEff : 0 < effectiveISIMoment halfMu tildeEps) (hσ : 0 ≤ σSq)
    (hMono : Monotone h) (hPos : ∀ k, 0 < h k) :
    ∃ iStar : ℕ, IsAdmissibleIndexISI halfMu P checkEps tildeEps σSq h iStar ∧
      (∀ i, IsAdmissibleIndexISI halfMu P checkEps tildeEps σSq h i →
        subProblemMSEISI halfMu P checkEps tildeEps σSq h iStar
            (candReceiverGainISI halfMu P checkEps tildeEps σSq h iStar) ≤
          subProblemMSEISI halfMu P checkEps tildeEps σSq h i
            (candReceiverGainISI halfMu P checkEps tildeEps σSq h i)) ∧
      let aStar := candReceiverGainISI halfMu P checkEps tildeEps σSq h iStar
      let bStar := optPowerPolicyISI halfMu P checkEps tildeEps aStar h
      0 < aStar ∧ (∀ k, |bStar k| ≤ Real.sqrt P) ∧
      (∃ lam, IsKKTP2 halfMu P checkEps tildeEps σSq h aStar bStar lam) ∧
      (∀ (a : ℝ) (b : Fin K → ℝ), (∀ k, |b k| ≤ Real.sqrt P) →
        otaMSEISI halfMu checkEps tildeEps σSq h aStar bStar ≤
          otaMSEISI halfMu checkEps tildeEps σSq h a b) ∧
      otaMSEISI halfMu checkEps tildeEps σSq h aStar bStar =
        subProblemMSEISI halfMu P checkEps tildeEps σSq h iStar aStar := by
  obtain ⟨iStar, hiAdm, hSubMin, haPos, hbFeas, hKKT, hGlobal, hMseEq⟩ :=
    exists_globalMin_p1 hK hP hCheck hEff hσ hMono hPos
  refine ⟨iStar, hiAdm, hSubMin, haPos, hbFeas, ?_, ?_, ?_⟩
  · simpa only [isKKTP2_iff_isKKTP1, candReceiverGainISI_eq_candReceiverGain,
      optPowerPolicyISI_eq_optPowerPolicy] using hKKT
  · intro a b hb
    rw [otaMSEISI_eq_otaMSENoISI, otaMSEISI_eq_otaMSENoISI,
      candReceiverGainISI_eq_candReceiverGain, optPowerPolicyISI_eq_optPowerPolicy]
    exact hGlobal a b hb
  · rw [otaMSEISI_eq_otaMSENoISI, candReceiverGainISI_eq_candReceiverGain,
      optPowerPolicyISI_eq_optPowerPolicy, subProblemMSEISI_eq_subProblemMSE]
    exact hMseEq

/-! ### Non-Vacuity Witness and Errata Counterexample -/

private lemma sum_fin2_lt_one_isi (g : Fin 2 → ℝ) : (∑ k : Fin 2 with k.1 < 1, g k) = g 0 := by
  have hF : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 1) = {0} := by decide
  rw [show (∑ k : Fin 2 with k.1 < 1, g k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 1), g k from rfl, hF, Finset.sum_singleton]

/-- Non-vacuity witness for Problem (P2) under ISI with `halfMu = 1`, `K = 2`,
`h = ![1, 10]`, `P = 1`, `σSq = 1 / 100`, `checkEps = 1`, and
`tildeEps q = if q = 0 then 1 else 1 / 10` (giving effective moment `6 / 5`), yielding
`i* = 1`, `a* = 100 / 121`, `b* = ![1, 121 / 1200]`, and ISI MSE `247 / 726`. -/
theorem p2_witness_interior :
    let h : Fin 2 → ℝ := ![1, 10]
    let tildeEps : ℤ → ℝ := fun q ↦ if q = 0 then 1 else 1 / 10
    let aStar : ℝ := candReceiverGainISI 1 1 1 tildeEps (1 / 100) h 1
    let bStar : Fin 2 → ℝ := optPowerPolicyISI 1 1 1 tildeEps aStar h
    effectiveISIMoment 1 tildeEps = 6 / 5 ∧
      IsAdmissibleIndexISI 1 1 1 tildeEps (1 / 100) h 1 ∧
      aStar = 100 / 121 ∧ bStar = ![1, 121 / 1200] ∧
      otaMSEISI 1 1 tildeEps (1 / 100) h aStar bStar = 247 / 726 ∧
      (∃ lam, IsKKTP2 1 1 1 tildeEps (1 / 100) h aStar bStar lam) := by
  dsimp only
  have hEff : effectiveISIMoment 1 (fun q : ℤ ↦ if q = 0 then 1 else 1 / 10) = 6 / 5 := by
    rw [effectiveISIMoment_def]
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    simp only [Nat.cast_one, hIcc]; norm_num
  have hPos : ∀ k : Fin 2, 0 < (![1, 10] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> simp
  have hGain1 : candReceiverGainISI 1 1 1 (fun q ↦ if q = 0 then 1 else 1 / 10)
      (1 / 100) ![1, 10] 1 = 100 / 121 := by
    rw [candReceiverGainISI_def, hEff, sum_fin2_lt_one_isi, sum_fin2_lt_one_isi]; simp; norm_num
  have hAdm1 : IsAdmissibleIndexISI 1 1 1 (fun q ↦ if q = 0 then 1 else 1 / 10)
      (1 / 100) ![1, 10] 1 := by
    rw [isAdmissibleIndexISI_def]; refine ⟨le_rfl, by omega, fun hi ↦ ?_⟩
    rw [hGain1, hEff]; simp [show (⟨1, hi⟩ : Fin 2) = 1 from rfl]; norm_num
  have hbStar : optPowerPolicyISI 1 1 1 (fun q ↦ if q = 0 then 1 else 1 / 10)
      (100 / 121) ![1, 10] = ![1, 121 / 1200] := by
    ext k; rw [optPowerPolicyISI_apply, hEff]; fin_cases k <;> simp <;> norm_num
  have hMse1 : otaMSEISI 1 1 (fun q ↦ if q = 0 then 1 else 1 / 10)
      (1 / 100) ![1, 10] (100 / 121) ![1, 121 / 1200] = 247 / 726 := by
    rw [otaMSEISI_eq_otaMSENoISI, hEff, otaMSENoISI_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp; norm_num
  have hKKT1 : ∃ lam, IsKKTP2 1 1 1 (fun q ↦ if q = 0 then 1 else 1 / 10)
      (1 / 100) ![1, 10] (100 / 121) ![1, 121 / 1200] lam := by
    rw [isKKTP2_iff_optPowerPolicyISI (by norm_num) (by rw [hEff]; norm_num) hPos]
    exact ⟨hbStar.symm, by rw [hEff, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num⟩
  exact ⟨hEff, hAdm1, hGain1, by rw [hGain1, hbStar], by rw [hGain1, hbStar, hMse1],
    by simpa only [hGain1, hbStar] using hKKT1⟩

/-- For `K = 2` devices with strictly increasing positive channels `h = ![1, 2]`, `halfMu = 1`,
`σSq = 1`, unit symbol period `T = 1`, the cosine-series waveform
`z = cosineFittedWaveform ⟨3/4, 1/8, 0, 0, 0, 0, 0, 1⟩`, and any Gaussian synchronization law
`gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩` (in particular every `σEps > 0`), there exist `P > 0`,
`a > 0`, interior feasible `b : Fin 2 → ℝ`, and strictly positive multipliers `lam : Fin 2 → ℝ`
such that all Lagrangian partial derivatives vanish and
`lam k * lagrangianP2 1 P checkEps tildeEps 1 h a b lam * (b k - Real.sqrt P) = 0` holds for every
`k`, yet `b k` equals neither `Real.sqrt P` nor
`checkEps / (a * h k * effectiveISIMoment 1 tildeEps)` (and `b ≠ optPowerPolicyISI ...`). -/
theorem literal_kkt_slackness_isi_counterexample (σEps : ℝ) :
    let c : CosineSeriesFit := ⟨3 / 4, 1 / 8, 0, 0, 0, 0, 0, 1⟩
    let z : ℝ → ℝ := cosineFittedWaveform c
    let μ : Measure ℝ := gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩
    let checkEps : ℝ := ∫ ε : ℝ, z ε ∂μ
    let tildeEps : ℤ → ℝ := fun q ↦ ∫ ε : ℝ, (z ((q : ℝ) + ε)) ^ 2 ∂μ
    let h : Fin 2 → ℝ := ![1, 2]
    ∃ (P a : ℝ) (b lam : Fin 2 → ℝ),
      0 < P ∧ 0 < a ∧ Monotone h ∧ (∀ k, 0 < h k) ∧
      0 < checkEps ∧ 0 < effectiveISIMoment 1 tildeEps ∧
      (∀ k, |b k| ≤ Real.sqrt P) ∧ (∀ k, 0 < lam k) ∧
      deriv (fun a' ↦ lagrangianP2 1 P checkEps tildeEps 1 h a' b lam) a = 0 ∧
      (∀ k, deriv (fun bk ↦
        lagrangianP2 1 P checkEps tildeEps 1 h a (Function.update b k bk) lam) (b k) = 0) ∧
      (∀ k, lam k * lagrangianP2 1 P checkEps tildeEps 1 h a b lam *
        (b k - Real.sqrt P) = 0) ∧
      (∀ k, b k ≠ Real.sqrt P ∧
        b k ≠ checkEps / (a * h k * effectiveISIMoment 1 tildeEps)) ∧
      b ≠ optPowerPolicyISI 1 P checkEps tildeEps a h := by
  dsimp only
  let c : CosineSeriesFit := ⟨3 / 4, 1 / 8, 0, 0, 0, 0, 0, 1⟩
  let z : ℝ → ℝ := cosineFittedWaveform c
  let v : NNReal := ⟨σEps ^ 2, sq_nonneg σEps⟩
  let checkEps : ℝ := ∫ ε : ℝ, z ε ∂gaussianReal 0 v
  let tildeEps : ℤ → ℝ := fun q ↦ ∫ ε : ℝ, (z ((q : ℝ) + ε)) ^ 2 ∂gaussianReal 0 v
  let h : Fin 2 → ℝ := ![1, 2]
  have hzVal : ∀ t : ℝ, 5 / 8 ≤ z t ∧ z t ≤ 7 / 8 := fun t ↦ by
    have hEq : z t = 3 / 4 + 1 / 8 * Real.cos t := by
      simp [z, c, cosineFittedWaveform_def]
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    rw [hEq]; constructor <;> linarith
  have hzInt : Integrable z (gaussianReal 0 v) :=
    Integrable.of_bound (continuous_cosineFittedWaveform c).aestronglyMeasurable (7 / 8)
      (Filter.Eventually.of_forall fun ε ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hzVal ε).1])]
        exact (hzVal ε).2)
  have hCheckLo : 5 / 8 ≤ checkEps := by
    calc (5 / 8 : ℝ) = ∫ _ : ℝ, (5 / 8 : ℝ) ∂gaussianReal 0 v := by simp
      _ ≤ checkEps := integral_mono (integrable_const _) hzInt fun ε ↦ (hzVal ε).1
  have hCheckHi : checkEps ≤ 7 / 8 := by
    calc checkEps ≤ ∫ _ : ℝ, (7 / 8 : ℝ) ∂gaussianReal 0 v :=
          integral_mono hzInt (integrable_const _) fun ε ↦ (hzVal ε).2
      _ = 7 / 8 := by simp
  have hTildeLo : ∀ q : ℤ, 25 / 64 ≤ tildeEps q := fun q ↦ by
    let fq : ℝ → ℝ := fun ε ↦ (z ((q : ℝ) + ε)) ^ 2
    have hCont : Continuous fq :=
      ((continuous_cosineFittedWaveform c).comp (continuous_const.add continuous_id)).pow 2
    have hInt : Integrable fq (gaussianReal 0 v) :=
      Integrable.of_bound hCont.aestronglyMeasurable (49 / 64)
        (Filter.Eventually.of_forall fun ε ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := (hzVal ((q : ℝ) + ε)).1
          have h2 := (hzVal ((q : ℝ) + ε)).2
          nlinarith)
    calc (25 / 64 : ℝ) = ∫ _ : ℝ, (25 / 64 : ℝ) ∂gaussianReal 0 v := by simp
      _ ≤ tildeEps q := integral_mono (integrable_const _) hInt fun ε ↦ by
          have h1 := (hzVal ((q : ℝ) + ε)).1; nlinarith
  let eff : ℝ := effectiveISIMoment 1 tildeEps
  have hEffLo : 75 / 64 ≤ eff := by
    dsimp [eff]; rw [effectiveISIMoment_def]
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    simp only [Nat.cast_one, hIcc]
    have hm1 := hTildeLo (-1); have h0 := hTildeLo 0; have hp1 := hTildeLo 1
    have hSum : ∑ x ∈ ({-1, 0, 1} : Finset ℤ), tildeEps x =
        tildeEps (-1) + tildeEps 0 + tildeEps 1 := by simp; ring
    rw [hSum]; linarith
  have hCheckPos : 0 < checkEps := by linarith
  have hEffPos : 0 < eff := by linarith
  let b : Fin 2 → ℝ := ![1, 1 / 2]
  let a : ℝ := (2 * checkEps) / (2 * eff + 1)
  have hDenPos : 0 < 2 * eff + 1 := by linarith
  have haPos : 0 < a := div_pos (by linarith) hDenPos
  have haEq : a * (2 * eff + 1) = 2 * checkEps := div_mul_cancel₀ _ hDenPos.ne'
  have haEffLt : a * eff < checkEps := by nlinarith
  have haCheckLt : 2 * a * checkEps < 1 := by
    have haHi : a ≤ 56 / 107 := by
      dsimp [a]; rw [div_le_iff₀ hDenPos]; linarith
    nlinarith
  let lam0 : ℝ := 2 * a * (checkEps - a * eff)
  have hLam0Pos : 0 < lam0 := mul_pos (by linarith) (sub_pos.mpr haEffLt)
  have hLam0Lt1 : lam0 < 1 := by dsimp [lam0]; nlinarith
  let lam : Fin 2 → ℝ := ![lam0, 2 * lam0]
  let mse : ℝ := otaMSEISI 1 checkEps tildeEps 1 h a b
  have hMseEq : mse = 2 - 2 * a * checkEps := by
    dsimp [mse, h, b]
    rw [otaMSEISI_eq_otaMSENoISI, otaMSENoISI_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [one_div, Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      inv_mul_cancel_right₀, one_mul]
    change _ * eff + 1 + (_ * eff + 1) - _ + _ = _
    nlinarith [haEq]
  have hMseGt1 : 1 < mse := by linarith
  let R : ℝ := (2 + mse / lam0) / 3
  have hRGt1 : 1 < R := by
    dsimp [R]
    have hDivGt1 : 1 < mse / lam0 := (one_lt_div hLam0Pos).mpr (by linarith)
    linarith
  let P : ℝ := R ^ 2
  have hPPos : 0 < P := sq_pos_of_pos (by linarith)
  have hSqrtP : Real.sqrt P = R := Real.sqrt_sq (by linarith)
  have hMono : Monotone h := fun k₁ k₂ hk ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [h] at hk ⊢
  have hPosH : ∀ k : Fin 2, 0 < h k := fun k ↦ by fin_cases k <;> simp [h]
  have hLagZero : lagrangianP2 1 P checkEps tildeEps 1 h a b lam = 0 := by
    rw [lagrangianP2_def]
    change mse + ∑ k : Fin 2, lam k * (b k - Real.sqrt P) = 0
    rw [Fin.sum_univ_two, hSqrtP]
    dsimp [lam, b, R]
    have hCancel : lam0 * (mse / lam0) = mse := mul_div_cancel₀ mse hLam0Pos.ne'
    linarith
  have hDerivA : deriv (fun a' ↦ lagrangianP2 1 P checkEps tildeEps 1 h a' b lam) a = 0 := by
    rw [(hasDerivAt_lagrangianP2_a 1 P checkEps tildeEps 1 h a b lam).deriv]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [b, h]; change 2 * (a * (_ * eff + _ * eff + 1) - _) = 0; linarith [haEq]
  have hDerivB : ∀ k : Fin 2, deriv (fun bk ↦
      lagrangianP2 1 P checkEps tildeEps 1 h a (Function.update b k bk) lam) (b k) = 0 := by
    intro k
    rw [(hasDerivAt_lagrangianP2_b 1 P checkEps tildeEps 1 h a b lam k).deriv]
    fin_cases k <;> { dsimp [b, h, lam, lam0]; change _ * eff * _ - _ + _ = 0; ring }
  have hNeBoth : ∀ k : Fin 2, b k ≠ Real.sqrt P ∧ b k ≠ checkEps / (a * h k * eff) := by
    intro k
    rw [hSqrtP]
    fin_cases k
    · dsimp [b, h]
      refine ⟨by linarith, fun hEq ↦ ?_⟩
      have hMul : (1 : ℝ) * (a * 1 * eff) = checkEps :=
        (eq_div_iff (by positivity : a * 1 * eff ≠ 0)).mp hEq
      linarith
    · dsimp [b, h]
      refine ⟨by linarith, fun hEq ↦ ?_⟩
      have hMul : (1 / 2 : ℝ) * (a * 2 * eff) = checkEps :=
        (eq_div_iff (by positivity : a * 2 * eff ≠ 0)).mp hEq
      linarith
  refine ⟨P, a, b, lam, hPPos, haPos, hMono, hPosH, hCheckPos, hEffPos, ?_, ?_,
    hDerivA, hDerivB, ?_, hNeBoth, ?_⟩
  · intro k; rw [hSqrtP]; fin_cases k <;> simp [b] <;> linarith
  · intro k; fin_cases k <;> simp [lam] <;> linarith
  · intro k; rw [hLagZero]; ring
  · intro hOpt
    have h0 := congrFun hOpt 0
    rw [optPowerPolicyISI_apply] at h0
    rcases min_cases (Real.sqrt P) (checkEps / (a * h 0 * eff)) with ⟨hMin, _⟩ | ⟨hMin, _⟩
    · exact (hNeBoth 0).1 (h0.trans hMin)
    · exact (hNeBoth 0).2 (h0.trans hMin)

end Papers.arxiv_2405_20877

end

end
