module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v1),
   https://arxiv.org/abs/2411.02694v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.ContinuousTime
public import Papers.arxiv_2411_02694.DiscreteTime
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Time and Discrete-Time Network Point Process Models

Formalization of classical multivariate Hawkes processes on networks, continuous-time network
point processes with arbitrary-length event time uncertainty, shrinking-window reduction to the
classical time-certain model, single-node reduction to the time-only model, and the discrete-time
network model with time-quantized influence kernels and future-interval prediction from Sections
2.2, 5.1, and 5.2 (and Appendices C.1–C.3) of:

- Xiuyuan Cheng, Tingnan Gong, and Yao Xie, *"Point processes with event time uncertainty"*,
  `arXiv:2411.02694v1`.

## Main declarations

- **Continuous-time network point process**:
  `Papers.arxiv_2411_02694.totalNetworkIntensity`,
  `Papers.arxiv_2411_02694.networkWindowProb`,
  `Papers.arxiv_2411_02694.networkWindowProb_eq_integral_exp_neg`,
  `Papers.arxiv_2411_02694.networkContLikelihood`,
  `Papers.arxiv_2411_02694.networkContLogLikelihood`,
  `Papers.arxiv_2411_02694.networkContLogLikelihood_eq`,
  `Papers.arxiv_2411_02694.networkContLogLikelihood_windows_eq`.
- **Single-node (`V = 1`) reduction to time-only model**:
  `Papers.arxiv_2411_02694.intervalIntegral_mul_exp_integral_eq_of_intervalIntegrable`,
  `Papers.arxiv_2411_02694.intervalIntegral_mul_exp_integral_eq`,
  `Papers.arxiv_2411_02694.totalNetworkIntensity_finOne`,
  `Papers.arxiv_2411_02694.networkWindowIntegral_unique_eq`,
  `Papers.arxiv_2411_02694.networkWindowProb_finOne_eq_windowEventProb`,
  `Papers.arxiv_2411_02694.networkContLikelihood_finOne_eq_contTimeLikelihood`,
  `Papers.arxiv_2411_02694.networkContLogLikelihood_finOne_eq_contTimeLogLikelihood`,
  `Papers.arxiv_2411_02694.networkContLogLikelihood_unique_eq`.
- **Classical network Hawkes intensity & shrinking-window reduction**:
  `Papers.arxiv_2411_02694.classicalNetworkHawkesIntensity`,
  `Papers.arxiv_2411_02694.classicalNetworkLogLikelihood`,
  `Papers.arxiv_2411_02694.networkKernelIntensity`,
  `Papers.arxiv_2411_02694.tendsto_networkKernelIntensity_of_shrink`,
  `Papers.arxiv_2411_02694.tendsto_div_networkWindowProb_of_shrink`,
  `Papers.arxiv_2411_02694.tendsto_networkContLogLikelihood_sub_log_windowLength`.
- **Discrete-time network model & time-quantized kernel**:
  `Papers.arxiv_2411_02694.IsTimeQuantizedKernel`,
  `Papers.arxiv_2411_02694.networkDiscreteIntensity`,
  `Papers.arxiv_2411_02694.networkDiscreteIntensity_eq`,
  `Papers.arxiv_2411_02694.totalDiscreteNetworkIntensity`,
  `Papers.arxiv_2411_02694.piecewiseNetworkIntensity`,
  `Papers.arxiv_2411_02694.networkDiscreteLogLikelihood_eq`,
  `Papers.arxiv_2411_02694.networkFutureIntervalPred`,
  `Papers.arxiv_2411_02694.networkFutureIntervalPred_eq`,
  `Papers.arxiv_2411_02694.networkFutureSurvivalPred`,
  `Papers.arxiv_2411_02694.networkFutureSurvivalPred_eq`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 2.2: `classicalNetworkHawkesIntensity`,
  `classicalNetworkLogLikelihood`.
- Section 5.1 & Appendix C.1:
  `totalNetworkIntensity`, `networkWindowProb`, `networkWindowProb_eq_integral_exp_neg`,
  `networkContLikelihood`, `networkContLogLikelihood`, `networkContLogLikelihood_eq`,
  `networkContLogLikelihood_windows_eq`.
- Section 5.1 Remark 5.1:
  `tendsto_div_networkWindowProb_of_shrink`,
  `tendsto_networkContLogLikelihood_sub_log_windowLength`,
  `tendsto_networkKernelIntensity_of_shrink`.
- Section 5.1 Remark 5.2 (single-node reduction):
  `totalNetworkIntensity_finOne`, `networkWindowProb_finOne_eq_windowEventProb`,
  `networkContLikelihood_finOne_eq_contTimeLikelihood`,
  `networkContLogLikelihood_finOne_eq_contTimeLogLikelihood`,
  `networkWindowIntegral_unique_eq`, `networkContLogLikelihood_unique_eq`.
- Section 5.1: `networkKernelIntensity`.
- Section 5.2 & Appendix C.2:
  `IsTimeQuantizedKernel`, `isTimeQuantizedKernel_iff`, `networkDiscreteIntensity`,
  `networkDiscreteIntensity_eq`.
- Section 5.2 & Appendix C.3: `networkDiscreteLogLikelihood_eq`,
  `networkFutureIntervalPred_eq`, `networkFutureSurvivalPred_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02694

open MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Continuous-Time Network Point Process & Likelihood -/

section ContinuousTimeNetwork

/-- Total network conditional intensity at time `t` summed over all `V` nodes. -/
def totalNetworkIntensity {V : ℕ} (lam : ℝ → Fin V → ℝ) (t : ℝ) : ℝ :=
  ∑ u : Fin V, lam t u

/-- Definitional unfolding of `totalNetworkIntensity`. -/
theorem totalNetworkIntensity_def {V : ℕ} (lam : ℝ → Fin V → ℝ) (t : ℝ) :
    totalNetworkIntensity lam t = ∑ u : Fin V, lam t u :=
  rfl

@[simp]
theorem totalNetworkIntensity_apply {V : ℕ} (lam : ℝ → Fin V → ℝ) (t : ℝ) :
    totalNetworkIntensity lam t = ∑ u : Fin V, lam t u :=
  rfl

/-- Conditional probability of observing an event in time window `(l, r]` at node `u` given prior
window right endpoint `a` and node-time conditional intensity `lam`. -/
noncomputable def networkWindowProb {V : ℕ} (a l r : ℝ) (lam : ℝ → Fin V → ℝ) (u : Fin V) : ℝ :=
  Real.exp (-∫ s in a..r, totalNetworkIntensity lam s) *
    ∫ t in l..r, lam t u * Real.exp (∫ s in t..r, totalNetworkIntensity lam s)

/-- Definitional unfolding of `networkWindowProb`. -/
theorem networkWindowProb_def {V : ℕ} (a l r : ℝ) (lam : ℝ → Fin V → ℝ) (u : Fin V) :
    networkWindowProb a l r lam u =
      Real.exp (-∫ s in a..r, totalNetworkIntensity lam s) *
        ∫ t in l..r, lam t u * Real.exp (∫ s in t..r, totalNetworkIntensity lam s) :=
  rfl

private lemma intervalIntegrable_totalNetworkIntensity {V : ℕ} {lam : ℝ → Fin V → ℝ}
    {a b : ℝ} (hint : ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume a b) :
    IntervalIntegrable (totalNetworkIntensity lam) volume a b := by
  have hsum : ∀ s : Finset (Fin V),
      IntervalIntegrable (fun t ↦ ∑ v ∈ s, lam t v) volume a b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp_rw [Finset.sum_insert hv]
      exact (hint v).add ih
  exact hsum Finset.univ

/-- Integral-of-survival representation of `networkWindowProb`: under interval integrability of
each node intensity on `a..r` and `l..r`, `networkWindowProb a l r lam u` equals
`∫ t in l..r, lam t u * exp (-∫ s in a..t, totalNetworkIntensity lam s)`. -/
theorem networkWindowProb_eq_integral_exp_neg {V : ℕ} (a l r : ℝ)
    (lam : ℝ → Fin V → ℝ) (u : Fin V)
    (hint_ar : ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume a r)
    (hint_lr : ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume l r) :
    networkWindowProb a l r lam u =
      ∫ t in l..r, lam t u * Real.exp (-∫ s in a..t, totalNetworkIntensity lam s) := by
  rw [networkWindowProb_def, ← intervalIntegral.integral_const_mul]
  have htot_ar := intervalIntegrable_totalNetworkIntensity hint_ar
  have htot_lr := intervalIntegrable_totalNetworkIntensity hint_lr
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htot_tr : IntervalIntegrable (totalNetworkIntensity lam) volume t r :=
    htot_lr.mono_set (Set.uIcc_subset_uIcc_right ht)
  have htot_at : IntervalIntegrable (totalNetworkIntensity lam) volume a t :=
    htot_ar.trans htot_tr.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals htot_at htot_tr
  have hexp :
      Real.exp (-∫ s in a..r, totalNetworkIntensity lam s) *
          Real.exp (∫ s in t..r, totalNetworkIntensity lam s) =
        Real.exp (-∫ s in a..t, totalNetworkIntensity lam s) := by
    rw [← Real.exp_add]
    congr 1
    linarith [hsplit]
  calc
    Real.exp (-∫ s in a..r, totalNetworkIntensity lam s) *
        (lam t u * Real.exp (∫ s in t..r, totalNetworkIntensity lam s))
      = lam t u *
          (Real.exp (-∫ s in a..r, totalNetworkIntensity lam s) *
            Real.exp (∫ s in t..r, totalNetworkIntensity lam s)) := by ring
    _ = lam t u * Real.exp (-∫ s in a..t, totalNetworkIntensity lam s) := by rw [hexp]

/-- Previous window right endpoint (`0` for the first window `k = 0`). -/
def prevWindowRight {n : ℕ} (right : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.1 = 0 then 0 else right ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

/-- Final window right endpoint (`0` when there are `0` events). -/
def lastWindowRight {n : ℕ} (right : Fin n → ℝ) : ℝ :=
  if h : n = 0 then 0 else right ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

@[simp]
theorem prevWindowRight_eq_prevRight {n : ℕ} {T : ℝ} (w : UncertainEventWindows n T)
    (k : Fin n) :
    prevWindowRight w.right k = w.prevRight k :=
  rfl

@[simp]
theorem lastWindowRight_eq_lastRight {n : ℕ} {T : ℝ} (w : UncertainEventWindows n T) :
    lastWindowRight w.right = w.lastRight :=
  rfl

/-- Continuous-time network point process likelihood over `[0, T]` for `n` non-overlapping
uncertainty windows `(left k, right k]` and event node locations `loc k`. -/
noncomputable def networkContLikelihood {n V : ℕ} (T : ℝ) (left right : Fin n → ℝ)
    (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) : ℝ :=
  (∏ k : Fin n, networkWindowProb (prevWindowRight right k) (left k) (right k) lam (loc k)) *
    Real.exp (-∫ s in lastWindowRight right..T, totalNetworkIntensity lam s)

/-- Definitional unfolding of `networkContLikelihood`. -/
theorem networkContLikelihood_def {n V : ℕ} (T : ℝ) (left right : Fin n → ℝ)
    (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) :
    networkContLikelihood T left right loc lam =
      (∏ k : Fin n,
          networkWindowProb (prevWindowRight right k) (left k) (right k) lam (loc k)) *
        Real.exp (-∫ s in lastWindowRight right..T, totalNetworkIntensity lam s) :=
  rfl

/-- Continuous-time network log-likelihood `log ℒ` for uncertain event windows
`w : UncertainEventWindows n T`, event node locations `loc : Fin n → Fin V`, and intensity
`lam : ℝ → Fin V → ℝ`. -/
noncomputable def networkContLogLikelihood {n V : ℕ} {T : ℝ}
    (w : UncertainEventWindows n T) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) : ℝ :=
  Real.log (networkContLikelihood T w.left w.right loc lam)

/-- Definitional unfolding of `networkContLogLikelihood`. -/
theorem networkContLogLikelihood_def {n V : ℕ} {T : ℝ}
    (w : UncertainEventWindows n T) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) :
    networkContLogLikelihood w loc lam =
      Real.log (networkContLikelihood T w.left w.right loc lam) :=
  rfl

private lemma uIcc_subset_uIcc_of_le {a b c d : ℝ} (ha : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Set.uIcc b c ⊆ Set.uIcc a d := by
  rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (ha.trans (hbc.trans hcd))]
  exact Set.Icc_subset_Icc ha hcd

private lemma sum_intervalIntegral_windows {n : ℕ} {T : ℝ} {g : ℝ → ℝ}
    {left right : Fin n → ℝ}
    (h0 : ∀ h : 0 < n, 0 ≤ left ⟨0, h⟩)
    (hlr : ∀ k : Fin n, left k < right k)
    (hsep : ∀ k : ℕ, ∀ hk : k + 1 < n, right ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left ⟨k + 1, hk⟩)
    (hTend : ∀ h : 0 < n, right ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (hint : IntervalIntegrable g volume 0 T) :
    (∑ k : Fin n, ∫ s in prevWindowRight right k..right k, g s) +
        ∫ s in lastWindowRight right..T, g s =
      ∫ s in (0 : ℝ)..T, g s := by
  induction n generalizing T with
  | zero =>
    simp [lastWindowRight]
  | succ n ih =>
    let w : UncertainEventWindows (n + 1) T := ⟨left, right, hlr, h0, hsep, hTend⟩
    let left' : Fin n → ℝ := fun j ↦ left j.castSucc
    let right' : Fin n → ℝ := fun j ↦ right j.castSucc
    have h0' : ∀ hn : 0 < n, 0 ≤ left' ⟨0, hn⟩ :=
      fun hn ↦ h0 (Nat.lt_trans hn (Nat.lt_succ_self n))
    have hlr' : ∀ j : Fin n, left' j < right' j := fun j ↦ hlr j.castSucc
    have hsep' : ∀ k : ℕ, ∀ hk : k + 1 < n,
        right' ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left' ⟨k + 1, hk⟩ :=
      fun k hk ↦ hsep k (Nat.lt_succ_of_lt hk)
    have hTend' : ∀ hn : 0 < n,
        right' ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ right (Fin.last n) := by
      intro hn
      have hk1 : (n - 1) + 1 < n + 1 := by omega
      have hs := hsep (n - 1) hk1
      have hidx1 : (⟨n - 1, Nat.lt_of_succ_lt hk1⟩ : Fin (n + 1)) =
          (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).castSucc := by ext; rfl
      have hidx2 : (⟨(n - 1) + 1, hk1⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp [Fin.last]; omega
      rw [hidx1, hidx2] at hs
      exact hs.trans (hlr (Fin.last n)).le
    have hr_nonneg : 0 ≤ right (Fin.last n) := w.nonneg_right (Fin.last n)
    have hr_le : right (Fin.last n) ≤ T := w.right_le (Fin.last n)
    have hint1 : IntervalIntegrable g volume 0 (right (Fin.last n)) :=
      hint.mono_set (uIcc_subset_uIcc_of_le le_rfl hr_nonneg hr_le)
    have hint2 : IntervalIntegrable g volume (right (Fin.last n)) T :=
      hint.mono_set (uIcc_subset_uIcc_of_le hr_nonneg hr_le le_rfl)
    have h_ih := ih h0' hlr' hsep' hTend' hint1
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin n,
        prevWindowRight right j.castSucc = prevWindowRight right' j := by
      intro ⟨j, hj⟩
      simp only [prevWindowRight, Fin.val_castSucc]
      split_ifs <;> rfl
    have hlast_prev : prevWindowRight right (Fin.last n) = lastWindowRight right' := by
      simp only [prevWindowRight, lastWindowRight, Fin.val_last]
      split_ifs with hn
      · rfl
      · congr 1
    have hlast_cur : lastWindowRight right = right (Fin.last n) := by
      simp [lastWindowRight, Fin.last]
    simp_rw [hcast]
    rw [hlast_prev, hlast_cur]
    calc
      ((∑ j : Fin n, ∫ s in prevWindowRight right' j..right' j, g s) +
          ∫ s in lastWindowRight right'..right (Fin.last n), g s) +
          ∫ s in right (Fin.last n)..T, g s
        = (∫ s in (0 : ℝ)..right (Fin.last n), g s) +
            ∫ s in right (Fin.last n)..T, g s := by rw [h_ih]
      _ = ∫ s in (0 : ℝ)..T, g s :=
          intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- Continuous-time network log-likelihood identity: for `n` non-overlapping event uncertainty
windows `(left k, right k]` with node locations `loc k` inside `[0, T]`, the log-likelihood
equals the sum of log window integrals minus the total integrated intensity over `[0, T]`. -/
theorem networkContLogLikelihood_eq {n V : ℕ} {T : ℝ}
    (left right : Fin n → ℝ) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ)
    (h0 : ∀ h : 0 < n, 0 ≤ left ⟨0, h⟩)
    (hlr : ∀ k : Fin n, left k < right k)
    (hsep : ∀ k : ℕ, ∀ hk : k + 1 < n, right ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left ⟨k + 1, hk⟩)
    (hTend : ∀ h : 0 < n, right ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (hint : ∀ u : Fin V, IntervalIntegrable (fun t ↦ lam t u) volume 0 T)
    (hpos : ∀ k : Fin n, 0 < ∫ t in left k..right k,
      lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s)) :
    Real.log (networkContLikelihood T left right loc lam) =
      (∑ k : Fin n, Real.log (∫ t in left k..right k,
        lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s))) -
      ∫ s in (0 : ℝ)..T, totalNetworkIntensity lam s := by
  rw [networkContLikelihood_def]
  simp only [networkWindowProb_def]
  set barLam := totalNetworkIntensity lam
  set W : Fin n → ℝ := fun k ↦
    ∫ t in left k..right k, lam t (loc k) * Real.exp (∫ s in t..right k, barLam s)
  set I : Fin n → ℝ := fun k ↦ ∫ s in prevWindowRight right k..right k, barLam s
  set Itail : ℝ := ∫ s in lastWindowRight right..T, barLam s
  have hterm_pos : ∀ k : Fin n, 0 < Real.exp (-I k) * W k :=
    fun k ↦ mul_pos (Real.exp_pos _) (hpos k)
  have hprod_pos : 0 < ∏ k : Fin n, Real.exp (-I k) * W k :=
    Finset.prod_pos fun k _ ↦ hterm_pos k
  rw [Real.log_mul hprod_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_prod fun k _ ↦ (hterm_pos k).ne']
  have hsum_log : (∑ k : Fin n, Real.log (Real.exp (-I k) * W k)) =
      (∑ k : Fin n, Real.log (W k)) - ∑ k : Fin n, I k := by
    have hterm_log : ∀ k : Fin n, Real.log (Real.exp (-I k) * W k) = Real.log (W k) - I k := by
      intro k
      rw [Real.log_mul (Real.exp_pos _).ne' (hpos k).ne', Real.log_exp]
      ring
    simp_rw [hterm_log, Finset.sum_sub_distrib]
  have hint_tot : IntervalIntegrable barLam volume 0 T :=
    intervalIntegrable_totalNetworkIntensity hint
  have hsum_I : (∑ k : Fin n, I k) + Itail = ∫ s in (0 : ℝ)..T, barLam s :=
    sum_intervalIntegral_windows h0 hlr hsep hTend hint_tot
  rw [hsum_log]
  linarith

/-- Continuous-time network log-likelihood identity stated directly on
`w : UncertainEventWindows n T`. -/
theorem networkContLogLikelihood_windows_eq {n V : ℕ} {T : ℝ}
    (w : UncertainEventWindows n T) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ)
    (hint : ∀ u : Fin V, IntervalIntegrable (fun t ↦ lam t u) volume 0 T)
    (hpos : ∀ k : Fin n, 0 < ∫ t in w.left k..w.right k,
      lam t (loc k) * Real.exp (∫ s in t..w.right k, totalNetworkIntensity lam s)) :
    networkContLogLikelihood w loc lam =
      (∑ k : Fin n, Real.log (∫ t in w.left k..w.right k,
        lam t (loc k) * Real.exp (∫ s in t..w.right k, totalNetworkIntensity lam s))) -
      ∫ s in (0 : ℝ)..T, totalNetworkIntensity lam s :=
  networkContLogLikelihood_eq w.left w.right loc lam
    w.first_nonneg w.left_lt_right w.nonoverlapping w.last_le hint hpos

/-! #### Single-node (`V = 1`) reduction to time-only model -/

/-- Fundamental calculus identity for the continuous-time hazard window integral under pure
interval integrability: `∫ t in l..r, f t * exp (∫ s in t..r, f s) = exp (∫ s in l..r, f s) - 1`
whenever `f` is interval integrable on `l..r`. -/
theorem intervalIntegral_mul_exp_integral_eq_of_intervalIntegrable {f : ℝ → ℝ} {l r : ℝ}
    (hint : IntervalIntegrable f volume l r) :
    ∫ t in l..r, f t * Real.exp (∫ s in t..r, f s) =
      Real.exp (∫ s in l..r, f s) - 1 := by
  set C : ℝ := ∫ s in l..r, f s
  set P : ℝ → ℝ := fun t ↦ ∫ s in l..t, f s
  set φ : ℝ → ℝ := fun x ↦ -Real.exp (C - x)
  have hP_ac : AbsolutelyContinuousOnInterval P l r :=
    hint.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have hP_ae : ∀ᵐ t, t ∈ Set.uIoc l r → HasDerivAt P (f t) t := by
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
    exact ht (Set.uIoc_subset_uIcc hmem) l Set.left_mem_uIcc
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((contDiff_const.sub contDiff_id).exp).neg
  have hφ_fderiv : ∀ x v : ℝ, fderiv ℝ φ x v = v * Real.exp (C - x) := by
    intro x v
    have hd : HasDerivAt φ (Real.exp (C - x)) x := by
      have h1 : HasDerivAt (fun y ↦ C - y) (-1) x := (hasDerivAt_id x).const_sub C
      convert h1.exp.neg using 1
      ring
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hsplit : ∀ t ∈ Set.uIcc l r, ∫ s in t..r, f s = C - P t := by
    intro t ht
    have hlt : IntervalIntegrable f volume l t :=
      hint.mono_set (Set.uIcc_subset_uIcc_left ht)
    have htr : IntervalIntegrable f volume t r :=
      hint.mono_set (Set.uIcc_subset_uIcc_right ht)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hlt htr
    linarith
  have hcongr : ∫ t in l..r, f t * Real.exp (∫ s in t..r, f s) =
      ∫ t in l..r, fderiv ℝ φ (P t) (f t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hφ_fderiv (P t) (f t), hsplit t ht]
  rw [hcongr, hP_ac.integral_fderiv_apply_eq_sub hP_ae hφ_cd]
  dsimp only [φ, P, C]
  simp only [intervalIntegral.integral_same, sub_zero, sub_self, Real.exp_zero]
  ring

/-- Fundamental calculus identity for the continuous-time hazard window integral when `f` is
continuous on `Set.uIcc l r`. -/
theorem intervalIntegral_mul_exp_integral_eq {f : ℝ → ℝ} {l r : ℝ}
    (hcont : ContinuousOn f (Set.uIcc l r)) :
    ∫ t in l..r, f t * Real.exp (∫ s in t..r, f s) =
      Real.exp (∫ s in l..r, f s) - 1 :=
  intervalIntegral_mul_exp_integral_eq_of_intervalIntegrable hcont.intervalIntegrable

/-- Single-node specialization (`V = 1`) of `totalNetworkIntensity`. -/
theorem totalNetworkIntensity_finOne (lam : ℝ → ℝ) (t : ℝ) :
    totalNetworkIntensity (fun s (_ : Fin 1) ↦ lam s) t = lam t :=
  Fin.sum_univ_one _

/-- Single-node specialization (`V = 1`) of the continuous-time network window integral,
reducing to `exp (∫ s in l..r, lam s 0) - 1`. -/
theorem networkWindowIntegral_unique_eq (lam : ℝ → Fin 1 → ℝ) {l r : ℝ}
    (hcont : ContinuousOn (fun t ↦ lam t 0) (Set.uIcc l r)) :
    ∫ t in l..r, lam t 0 * Real.exp (∫ s in t..r, totalNetworkIntensity lam s) =
      Real.exp (∫ s in l..r, lam s 0) - 1 := by
  have htot : ∀ s, totalNetworkIntensity lam s = lam s 0 :=
    fun s ↦ Fin.sum_univ_one (lam s)
  simp_rw [htot]
  exact intervalIntegral_mul_exp_integral_eq hcont

/-- Single-node reduction (`V = 1`) of `networkWindowProb` to the time-only `windowEventProb`
when `prevR ≤ l ≤ r` and `lam` is interval integrable on `prevR..r`. -/
theorem networkWindowProb_finOne_eq_windowEventProb {prevR l r : ℝ} {lam : ℝ → ℝ}
    (hal : prevR ≤ l) (hlr : l ≤ r) (hlam : IntervalIntegrable lam volume prevR r) :
    networkWindowProb prevR l r (fun t (_ : Fin 1) ↦ lam t) 0 =
      windowEventProb prevR l r lam := by
  have hl_mem : l ∈ Set.uIcc prevR r :=
    (Set.uIcc_of_le (hal.trans hlr)).symm ▸ ⟨hal, hlr⟩
  have hlam_lr : IntervalIntegrable lam volume l r :=
    hlam.mono_set (Set.uIcc_subset_uIcc_right hl_mem)
  rw [networkWindowProb_def]
  simp_rw [totalNetworkIntensity_finOne]
  rw [intervalIntegral_mul_exp_integral_eq_of_intervalIntegrable hlam_lr,
    windowEventProb_eq_exp_mul_sub_one hal hlr hlam]

/-- Single-node reduction (`V = 1`) of `networkContLikelihood` to `contTimeLikelihood` for any
uncertain event windows `w : UncertainEventWindows n T` and interval-integrable intensity `lam`. -/
theorem networkContLikelihood_finOne_eq_contTimeLikelihood {n : ℕ} {T : ℝ}
    (w : UncertainEventWindows n T) (loc : Fin n → Fin 1) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T) :
    networkContLikelihood T w.left w.right loc (fun t (_ : Fin 1) ↦ lam t) =
      contTimeLikelihood w lam := by
  rw [networkContLikelihood_def, contTimeLikelihood_def]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hloc : loc k = 0 := Fin.eq_zero (loc k)
    have hsub : Set.uIcc (w.prevRight k) (w.right k) ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le (w.prevRight_lt_right k).le, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc (w.nonneg_prevRight k) (w.right_le k)
    rw [hloc, prevWindowRight_eq_prevRight]
    exact networkWindowProb_finOne_eq_windowEventProb
      (w.prevRight_le_left k) (w.left_lt_right k).le (hlam.mono_set hsub)
  · rw [lastWindowRight_eq_lastRight, survivalFromHazard_def]
    simp_rw [totalNetworkIntensity_finOne]

/-- Single-node reduction (`V = 1`) of `networkContLogLikelihood` to `contTimeLogLikelihood`
bridging the network likelihood model to the time-only continuous-time model. -/
theorem networkContLogLikelihood_finOne_eq_contTimeLogLikelihood {n : ℕ} {T : ℝ}
    (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T) :
    networkContLogLikelihood w (fun _ ↦ 0) (fun t (_ : Fin 1) ↦ lam t) =
      contTimeLogLikelihood w lam := by
  rw [networkContLogLikelihood_def, contTimeLogLikelihood_def,
    networkContLikelihood_finOne_eq_contTimeLikelihood w (fun _ ↦ 0) lam hT hlam]

/-- Single-node specialization (`V = 1`) of the continuous-time network log-likelihood, reducing
to the time-only log-likelihood expression. -/
theorem networkContLogLikelihood_unique_eq {n : ℕ} {T : ℝ}
    (left right : Fin n → ℝ) (loc : Fin n → Fin 1) (lam : ℝ → Fin 1 → ℝ)
    (h0 : ∀ h : 0 < n, 0 ≤ left ⟨0, h⟩)
    (hlr : ∀ k : Fin n, left k < right k)
    (hsep : ∀ k : ℕ, ∀ hk : k + 1 < n, right ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left ⟨k + 1, hk⟩)
    (hTend : ∀ h : 0 < n, right ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (hcont : ContinuousOn (fun t ↦ lam t 0) (Set.uIcc 0 T))
    (hpos : ∀ k : Fin n, 0 < ∫ s in left k..right k, lam s 0) :
    Real.log (networkContLikelihood T left right loc lam) =
      (∑ k : Fin n, Real.log (Real.exp (∫ s in left k..right k, lam s 0) - 1)) -
        ∫ s in (0 : ℝ)..T, lam s 0 := by
  let w : UncertainEventWindows n T := ⟨left, right, hlr, h0, hsep, hTend⟩
  have hloc : ∀ k : Fin n, loc k = 0 := fun k ↦ Fin.eq_zero (loc k)
  have htot : ∀ s, totalNetworkIntensity lam s = lam s 0 :=
    fun s ↦ Fin.sum_univ_one (lam s)
  have hint : ∀ u : Fin 1, IntervalIntegrable (fun t ↦ lam t u) volume 0 T := by
    intro u
    rw [Fin.eq_zero u]
    exact hcont.intervalIntegrable
  have hcont_k : ∀ k : Fin n, ContinuousOn (fun t ↦ lam t 0) (Set.uIcc (left k) (right k)) :=
    fun k ↦ hcont.mono
      (uIcc_subset_uIcc_of_le (w.nonneg_left k) (hlr k).le (w.right_le k))
  have hwin : ∀ k : Fin n,
      (∫ t in left k..right k,
        lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s)) =
      Real.exp (∫ s in left k..right k, lam s 0) - 1 := by
    intro k
    rw [hloc k]
    exact networkWindowIntegral_unique_eq lam (hcont_k k)
  have hpos' : ∀ k : Fin n, 0 < ∫ t in left k..right k,
      lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s) := by
    intro k
    rw [hwin k]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos k))
  rw [networkContLogLikelihood_eq left right loc lam h0 hlr hsep hTend hint hpos']
  simp_rw [hwin, htot]

/-! #### Classical time-certain network Hawkes model & shrinking-window limit -/

/-- Classical time-certain multivariate Hawkes conditional intensity on a `V`-node network with
baseline `μ`, influence kernel `k`, exact event timestamps `eventTimes`, and event locations
`loc`. -/
noncomputable def classicalNetworkHawkesIntensity {n V : ℕ} (μ : Fin V → ℝ)
    (k : ℝ → ℝ → Fin V → Fin V → ℝ) (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V)
    (t : ℝ) (u : Fin V) : ℝ :=
  μ u + ∑ i : Fin n, if eventTimes i < t then k (eventTimes i) t (loc i) u else 0

/-- Definitional unfolding of `classicalNetworkHawkesIntensity`. -/
theorem classicalNetworkHawkesIntensity_def {n V : ℕ} (μ : Fin V → ℝ)
    (k : ℝ → ℝ → Fin V → Fin V → ℝ) (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V)
    (t : ℝ) (u : Fin V) :
    classicalNetworkHawkesIntensity μ k eventTimes loc t u =
      μ u + ∑ i : Fin n, if eventTimes i < t then k (eventTimes i) t (loc i) u else 0 :=
  rfl

/-- Classical time-certain network point process log-likelihood over `[0, T]` for exact event
timestamps `eventTimes : Fin n → ℝ`, event locations `loc : Fin n → Fin V`, and intensity `lam`. -/
noncomputable def classicalNetworkLogLikelihood {n V : ℕ} (T : ℝ)
    (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) : ℝ :=
  (∑ k : Fin n, Real.log (lam (eventTimes k) (loc k))) -
    ∫ s in (0 : ℝ)..T, totalNetworkIntensity lam s

/-- Definitional unfolding of `classicalNetworkLogLikelihood`. -/
theorem classicalNetworkLogLikelihood_def {n V : ℕ} (T : ℝ)
    (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V) (lam : ℝ → Fin V → ℝ) :
    classicalNetworkLogLikelihood T eventTimes loc lam =
      (∑ k : Fin n, Real.log (lam (eventTimes k) (loc k))) -
        ∫ s in (0 : ℝ)..T, totalNetworkIntensity lam s :=
  rfl

private lemma tendsto_windowAverage_fun_of_shrink {ι : Type*} {F : Filter ι}
    (G : ι → ℝ → ℝ) (L : ℝ) (l r : ι → ℝ)
    (hlr : ∀ m, l m < r m)
    (hint : ∀ m, IntervalIntegrable (G m) volume (l m) (r m))
    (hunif : ∀ ε > 0, ∀ᶠ m in F, ∀ t ∈ Set.uIcc (l m) (r m), ‖G m t - L‖ ≤ ε) :
    Filter.Tendsto (fun m ↦ (1 / (r m - l m)) * ∫ t in l m..r m, G m t) F (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with m hm
  have hpos : 0 < r m - l m := sub_pos.mpr (hlr m)
  have hsub :
      (1 / (r m - l m)) * (∫ t in l m..r m, G m t) - L =
        (1 / (r m - l m)) * ∫ t in l m..r m, (G m t - L) := by
    rw [intervalIntegral.integral_sub (hint m) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  have hint_norm : ‖∫ t in l m..r m, (G m t - L)‖ ≤ (ε / 2) * |r m - l m| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hm t (Set.uIoc_subset_uIcc ht)
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub, norm_mul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hpos)]
  rw [abs_of_pos hpos] at hint_norm
  have hle : (1 / (r m - l m)) * ‖∫ t in l m..r m, (G m t - L)‖ ≤ ε / 2 := by
    calc
      (1 / (r m - l m)) * ‖∫ t in l m..r m, (G m t - L)‖
        ≤ (1 / (r m - l m)) * ((ε / 2) * (r m - l m)) :=
          mul_le_mul_of_nonneg_left hint_norm (one_div_pos.mpr hpos).le
      _ = ε / 2 := by field_simp
  exact hle.trans_lt (half_lt_self hε)

private lemma norm_window_tail_integral_lt {ι : Type*} {F : Filter ι}
    {barLam : ℝ → ℝ} {t_k : ℝ} {l r : ι → ℝ}
    (hlr : ∀ m, l m < r m)
    (hmem : ∀ m, t_k ∈ Set.Ioc (l m) (r m))
    (hshrink : Filter.Tendsto (fun m ↦ r m - l m) F (𝓝 0))
    (hcont_bar : ContinuousAt barLam t_k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in F, ∀ t ∈ Set.Icc (l m) (r m), ‖∫ s in t..r m, barLam s‖ < η := by
  obtain ⟨δ_bar, hδ_bar, hball_bar⟩ := Metric.continuousAt_iff.mp hcont_bar 1 zero_lt_one
  set M : ℝ := |barLam t_k| + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := min δ_bar (η / M)
  have hδ_pos : 0 < δ := lt_min hδ_bar (div_pos hη hM_pos)
  have hlen : ∀ᶠ m in F, r m - l m < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hshrink δ hδ_pos] with m hm
    simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hlr m))] using hm
  filter_upwards [hlen] with m hm t ht
  have htk := hmem m
  have hnorm_le : ‖∫ s in t..r m, barLam s‖ ≤ M * |r m - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht.2] at hs
    have hdist_s : dist s t_k < δ_bar := by
      have h1 : dist s t_k < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, hs.1, hs.2, htk.1, htk.2]
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hs_diff : |barLam s - barLam t_k| < 1 := by
      simpa [Real.dist_eq] using hball_bar hdist_s
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (barLam s) (barLam t_k)]
  have hrt : |r m - t| ≤ r m - l m := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  calc
    ‖∫ s in t..r m, barLam s‖ ≤ M * |r m - t| := hnorm_le
    _ ≤ M * (r m - l m) := mul_le_mul_of_nonneg_left hrt hM_pos.le
    _ < M * δ := mul_lt_mul_of_pos_left hm hM_pos
    _ ≤ M * (η / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
    _ = η := mul_div_cancel₀ η hM_pos.ne'

private lemma tendsto_windowIntegral_mul_exp_of_shrink {ι : Type*} {F : Filter ι} {V : ℕ}
    (t_k : ℝ) (l r : ι → ℝ) (lam : ℝ → Fin V → ℝ) (u : Fin V)
    (hlr : ∀ m, l m < r m)
    (hmem : ∀ m, t_k ∈ Set.Ioc (l m) (r m))
    (hshrink : Filter.Tendsto (fun m ↦ r m - l m) F (𝓝 0))
    (hint_win : ∀ m, ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume (l m) (r m))
    (hcont : ∀ v : Fin V, ContinuousAt (fun t ↦ lam t v) t_k) :
    Filter.Tendsto
      (fun m ↦ (1 / (r m - l m)) *
        ∫ t in l m..r m, lam t u * Real.exp (∫ s in t..r m, totalNetworkIntensity lam s))
      F (𝓝 (lam t_k u)) := by
  set barLam := totalNetworkIntensity lam
  have hcont_bar : ContinuousAt barLam t_k :=
    tendsto_finsetSum Finset.univ fun v _ ↦ hcont v
  have htot_win : ∀ m, IntervalIntegrable barLam volume (l m) (r m) :=
    fun m ↦ intervalIntegrable_totalNetworkIntensity (hint_win m)
  have hint_G : ∀ m, IntervalIntegrable
      (fun t ↦ lam t u * Real.exp (∫ s in t..r m, barLam s)) volume (l m) (r m) := by
    intro m
    have hP_cont : ContinuousOn (fun t ↦ ∫ s in l m..t, barLam s)
        (Set.uIcc (l m) (r m)) :=
      intervalIntegral.continuousOn_primitive_interval' (htot_win m) Set.left_mem_uIcc
    have hexp_cont : ContinuousOn (fun t ↦ Real.exp (∫ s in t..r m, barLam s))
        (Set.uIcc (l m) (r m)) := by
      have hc : ContinuousOn (fun _ : ℝ ↦ ∫ s in l m..r m, barLam s) (Set.uIcc (l m) (r m)) :=
        continuousOn_const
      refine ((hc.sub hP_cont).rexp).congr fun t ht ↦ ?_
      have hlt : IntervalIntegrable barLam volume (l m) t :=
        (htot_win m).mono_set (Set.uIcc_subset_uIcc_left ht)
      have htr : IntervalIntegrable barLam volume t (r m) :=
        (htot_win m).mono_set (Set.uIcc_subset_uIcc_right ht)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hlt htr
      simp only [Pi.sub_apply]
      congr 1
      linarith
    exact (hint_win m u).mul_continuousOn hexp_cont
  refine tendsto_windowAverage_fun_of_shrink
    (fun m t ↦ lam t u * Real.exp (∫ s in t..r m, barLam s))
    (lam t_k u) l r hlr hint_G ?_
  intro ε hε
  set η : ℝ := ε / (2 * (|lam t_k u| + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hexp_cont0 : ContinuousAt (fun x : ℝ ↦ Real.exp x - 1) 0 :=
    (Real.continuous_exp.sub continuous_const).continuousAt
  obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.continuousAt_iff.mp hexp_cont0 η hη_pos
  have hexp_zero : Real.exp (0 : ℝ) - 1 = 0 := by simp
  set η_u : ℝ := min 1 (ε / (2 * (1 + η)))
  have hη_u_pos : 0 < η_u := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.continuousAt_iff.mp (hcont u) η_u hη_u_pos
  have hlen_u : ∀ᶠ m in F, r m - l m < δ_u := by
    filter_upwards [Metric.tendsto_nhds.mp hshrink δ_u hδ_u] with m hm
    simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hlr m))] using hm
  filter_upwards [hlen_u,
      norm_window_tail_integral_lt hlr hmem hshrink hcont_bar hδ_e] with m hm_u hm_int t ht
  rw [Set.uIcc_of_le (hlr m).le] at ht
  have htk := hmem m
  have hdist_t : dist t t_k < δ_u := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, htk.1, htk.2]
  have hlam_diff : |lam t u - lam t_k u| < η_u := by
    simpa [Real.dist_eq] using hball_u hdist_t
  have hexp_diff : |Real.exp (∫ s in t..r m, barLam s) - 1| < η := by
    have hdist_int : dist (∫ s in t..r m, barLam s) 0 < δ_e := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hm_int t ht
    simpa [Real.dist_eq, hexp_zero] using hball_e hdist_int
  have hexp_bound : |Real.exp (∫ s in t..r m, barLam s)| ≤ 1 + η := by
    have h1 := abs_sub_abs_le_abs_sub (Real.exp (∫ s in t..r m, barLam s)) 1
    simp only [abs_one] at h1
    linarith
  rw [Real.norm_eq_abs]
  have hdecomp :
      lam t u * Real.exp (∫ s in t..r m, barLam s) - lam t_k u =
        (lam t u - lam t_k u) * Real.exp (∫ s in t..r m, barLam s) +
          lam t_k u * (Real.exp (∫ s in t..r m, barLam s) - 1) := by ring
  rw [hdecomp]
  have hpart1 : |(lam t u - lam t_k u) * Real.exp (∫ s in t..r m, barLam s)| ≤ ε / 2 := by
    rw [abs_mul]
    calc
      |lam t u - lam t_k u| * |Real.exp (∫ s in t..r m, barLam s)|
        ≤ η_u * (1 + η) := mul_le_mul hlam_diff.le hexp_bound (abs_nonneg _) hη_u_pos.le
      _ ≤ (ε / (2 * (1 + η))) * (1 + η) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
  have hpart2 : |lam t_k u * (Real.exp (∫ s in t..r m, barLam s) - 1)| ≤ ε / 2 := by
    rw [abs_mul]
    calc
      |lam t_k u| * |Real.exp (∫ s in t..r m, barLam s) - 1|
        ≤ (|lam t_k u| + 1) * η :=
          mul_le_mul (by linarith) hexp_diff.le (abs_nonneg _) (by positivity)
      _ = ε / 2 := by dsimp [η]; field_simp
  exact (abs_add_le _ _).trans (by linarith)

/-- Shrinking-window conditional event density limit: as the uncertainty window `(l m, r m]`
containing `t_k` shrinks in length to `0`, `(1 / (r m - l m)) * networkWindowProb prevR (l m)
(r m) lam u` converges to `lam t_k u * exp (-∫ s in prevR..t_k, totalNetworkIntensity lam s)`. -/
theorem tendsto_div_networkWindowProb_of_shrink {ι : Type*} {F : Filter ι} {V : ℕ}
    (prevR t_k : ℝ) (l r : ι → ℝ) (lam : ℝ → Fin V → ℝ) (u : Fin V)
    (hlr : ∀ m, l m < r m)
    (hmem : ∀ m, t_k ∈ Set.Ioc (l m) (r m))
    (hshrink : Filter.Tendsto (fun m ↦ r m - l m) F (𝓝 0))
    (hint_prev : ∀ m, ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume prevR (r m))
    (hint_win : ∀ m, ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume (l m) (r m))
    (hcont : ∀ v : Fin V, ContinuousAt (fun t ↦ lam t v) t_k) :
    Filter.Tendsto
      (fun m ↦ (1 / (r m - l m)) * networkWindowProb prevR (l m) (r m) lam u) F
      (𝓝 (lam t_k u * Real.exp (-∫ s in prevR..t_k, totalNetworkIntensity lam s))) := by
  set barLam := totalNetworkIntensity lam
  have hcont_bar : ContinuousAt barLam t_k :=
    tendsto_finsetSum Finset.univ fun v _ ↦ hcont v
  have htot_prev : ∀ m, IntervalIntegrable barLam volume prevR (r m) :=
    fun m ↦ intervalIntegrable_totalNetworkIntensity (hint_prev m)
  have htot_win : ∀ m, IntervalIntegrable barLam volume (l m) (r m) :=
    fun m ↦ intervalIntegrable_totalNetworkIntensity (hint_win m)
  have hint_tail_tendsto :
      Filter.Tendsto (fun m ↦ ∫ s in t_k..r m, barLam s) F (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [norm_window_tail_integral_lt hlr hmem hshrink hcont_bar hε] with m hm
    simpa [Real.dist_eq, Real.norm_eq_abs] using hm t_k ⟨(hmem m).1.le, (hmem m).2⟩
  have hexp_tendsto :
      Filter.Tendsto (fun m ↦ Real.exp (-∫ s in prevR..r m, barLam s)) F
        (𝓝 (Real.exp (-∫ s in prevR..t_k, barLam s))) := by
    have hint_eq : ∀ m, ∫ s in prevR..r m, barLam s =
        (∫ s in prevR..t_k, barLam s) + ∫ s in t_k..r m, barLam s := by
      intro m
      have htk_mem : t_k ∈ Set.uIcc (l m) (r m) :=
        (Set.uIcc_of_le (hlr m).le).symm ▸ ⟨(hmem m).1.le, (hmem m).2⟩
      have htr : IntervalIntegrable barLam volume t_k (r m) :=
        (htot_win m).mono_set (Set.uIcc_subset_uIcc_right htk_mem)
      have hpt : IntervalIntegrable barLam volume prevR t_k :=
        (htot_prev m).trans htr.symm
      exact (intervalIntegral.integral_add_adjacent_intervals hpt htr).symm
    simp_rw [hint_eq]
    have h1 : Filter.Tendsto
        (fun m ↦ -((∫ s in prevR..t_k, barLam s) + ∫ s in t_k..r m, barLam s)) F
        (𝓝 (-∫ s in prevR..t_k, barLam s)) := by
      simpa using (hint_tail_tendsto.const_add (∫ s in prevR..t_k, barLam s)).neg
    exact Real.continuous_exp.continuousAt.tendsto.comp h1
  have hwin_tendsto := tendsto_windowIntegral_mul_exp_of_shrink
    t_k l r lam u hlr hmem hshrink hint_win hcont
  refine (hwin_tendsto.mul hexp_tendsto).congr fun m ↦ ?_
  rw [networkWindowProb_def]
  ring

/-- Shrinking-window convergence of the normalized continuous-time network log-likelihood
`networkContLogLikelihood (w m) loc lam - ∑ k, log |Δ_k|` to the classical time-certain
network log-likelihood `classicalNetworkLogLikelihood T eventTimes loc lam`. -/
theorem tendsto_networkContLogLikelihood_sub_log_windowLength {ι : Type*} {F : Filter ι}
    {n V : ℕ} {T : ℝ}
    (w : ι → UncertainEventWindows n T) (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V)
    (lam : ℝ → Fin V → ℝ)
    (hT : 0 ≤ T)
    (hmem : ∀ m k, eventTimes k ∈ (w m).interval k)
    (hshrink : ∀ k, Filter.Tendsto (fun m ↦ (w m).windowLength k) F (𝓝 0))
    (hint : ∀ v : Fin V, IntervalIntegrable (fun s ↦ lam s v) volume 0 T)
    (hcont : ∀ k v, ContinuousAt (fun t ↦ lam t v) (eventTimes k))
    (hpos_win : ∀ m k, 0 < ∫ t in (w m).left k..(w m).right k,
      lam t (loc k) * Real.exp (∫ s in t..(w m).right k, totalNetworkIntensity lam s))
    (hpos_lim : ∀ k, 0 < lam (eventTimes k) (loc k)) :
    Filter.Tendsto
      (fun m ↦ networkContLogLikelihood (w m) loc lam -
        ∑ k : Fin n, Real.log ((w m).windowLength k))
      F (𝓝 (classicalNetworkLogLikelihood T eventTimes loc lam)) := by
  have hint_win : ∀ m k v,
      IntervalIntegrable (fun s ↦ lam s v) volume ((w m).left k) ((w m).right k) := by
    intro m k v
    have hsub : Set.uIcc ((w m).left k) ((w m).right k) ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ((w m).left_lt_right k).le, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc ((w m).nonneg_left k) ((w m).right_le k)
    exact (hint v).mono_set hsub
  have hsum_tendsto :
      Filter.Tendsto
        (fun m ↦ ∑ k : Fin n, Real.log ((1 / (w m).windowLength k) *
          ∫ t in (w m).left k..(w m).right k,
            lam t (loc k) * Real.exp (∫ s in t..(w m).right k, totalNetworkIntensity lam s)))
        F (𝓝 (∑ k : Fin n, Real.log (lam (eventTimes k) (loc k)))) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have hk_avg := tendsto_windowIntegral_mul_exp_of_shrink
      (eventTimes k) (fun m ↦ (w m).left k) (fun m ↦ (w m).right k) lam (loc k)
      (fun m ↦ (w m).left_lt_right k) (fun m ↦ hmem m k) (hshrink k)
      (fun m v ↦ hint_win m k v) (fun v ↦ hcont k v)
    have hk_avg' : Filter.Tendsto
        (fun m ↦ (1 / (w m).windowLength k) *
          ∫ t in (w m).left k..(w m).right k,
            lam t (loc k) * Real.exp (∫ s in t..(w m).right k, totalNetworkIntensity lam s))
        F (𝓝 (lam (eventTimes k) (loc k))) := by
      simpa only [UncertainEventWindows.windowLength_def] using hk_avg
    exact (Real.continuousAt_log (hpos_lim k).ne').tendsto.comp hk_avg'
  have hmain := hsum_tendsto.sub_const (∫ s in (0 : ℝ)..T, totalNetworkIntensity lam s)
  rw [← classicalNetworkLogLikelihood_def] at hmain
  refine hmain.congr fun m ↦ ?_
  rw [networkContLogLikelihood_windows_eq (w m) loc lam hint (hpos_win m)]
  have hlog_sub :
      (∑ k : Fin n, Real.log ((1 / (w m).windowLength k) *
        ∫ t in (w m).left k..(w m).right k,
          lam t (loc k) * Real.exp (∫ s in t..(w m).right k, totalNetworkIntensity lam s))) =
      (∑ k : Fin n, Real.log (∫ t in (w m).left k..(w m).right k,
        lam t (loc k) * Real.exp (∫ s in t..(w m).right k, totalNetworkIntensity lam s))) -
      ∑ k : Fin n, Real.log ((w m).windowLength k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlen_pos : 0 < (w m).windowLength k := (w m).windowLength_pos k
    rw [one_div_mul_eq_div, Real.log_div (hpos_win m k).ne' hlen_pos.ne']
  linarith [hlog_sub]

end ContinuousTimeNetwork

/-! ### 2. Discrete-Time Network Model & Time-Quantized Kernel -/

section DiscreteTimeNetwork

/-- Continuous-time spatial-temporal Hawkes conditional intensity on a `V`-node network with
baseline `μ`, kernel `k`, uncertainty windows `(l i, r i]`, and event nodes `loc i`. -/
noncomputable def networkKernelIntensity {n V : ℕ} (μ : Fin V → ℝ)
    (k : ℝ → ℝ → Fin V → Fin V → ℝ) (l r : Fin n → ℝ) (loc : Fin n → Fin V)
    (t : ℝ) (u : Fin V) : ℝ :=
  μ u + ∑ i : Fin n, if r i < t then (1 / (r i - l i)) * ∫ t' in l i..r i, k t' t (loc i) u else 0

/-- Definitional unfolding of `networkKernelIntensity`. -/
theorem networkKernelIntensity_def {n V : ℕ} (μ : Fin V → ℝ)
    (k : ℝ → ℝ → Fin V → Fin V → ℝ) (l r : Fin n → ℝ) (loc : Fin n → Fin V)
    (t : ℝ) (u : Fin V) :
    networkKernelIntensity μ k l r loc t u =
      μ u + ∑ i : Fin n,
        if r i < t then (1 / (r i - l i)) * ∫ t' in l i..r i, k t' t (loc i) u else 0 :=
  rfl

/-- Shrinking-window convergence of the continuous-time network Hawkes kernel intensity
`networkKernelIntensity` to the classical time-certain multivariate Hawkes intensity
`classicalNetworkHawkesIntensity` as window lengths `r m i - l m i` converge to `0`. -/
theorem tendsto_networkKernelIntensity_of_shrink {ι : Type*} {F : Filter ι} {n V : ℕ}
    (μ : Fin V → ℝ) (k : ℝ → ℝ → Fin V → Fin V → ℝ)
    (l r : ι → Fin n → ℝ) (eventTimes : Fin n → ℝ) (loc : Fin n → Fin V)
    (t : ℝ) (u : Fin V)
    (hlr : ∀ m i, l m i < r m i)
    (hmem : ∀ m i, eventTimes i ∈ Set.Ioc (l m i) (r m i))
    (hshrink : ∀ i, Filter.Tendsto (fun m ↦ r m i - l m i) F (𝓝 0))
    (hint : ∀ m i, IntervalIntegrable (fun t' ↦ k t' t (loc i) u) volume (l m i) (r m i))
    (hcont : ∀ i, ContinuousAt (fun t' ↦ k t' t (loc i) u) (eventTimes i)) :
    Filter.Tendsto (fun m ↦ networkKernelIntensity μ k (l m) (r m) loc t u) F
      (𝓝 (classicalNetworkHawkesIntensity μ k eventTimes loc t u)) := by
  simp only [networkKernelIntensity_def, classicalNetworkHawkesIntensity_def]
  refine Tendsto.const_add (μ u) (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
  rcases lt_trichotomy (eventTimes i) t with hlt | heq | hgt
  · have hright_tendsto : Filter.Tendsto (fun m ↦ r m i) F (𝓝 (eventTimes i)) := by
      have h0 : Filter.Tendsto (fun m ↦ r m i - eventTimes i) F (𝓝 0) := by
        refine squeeze_zero (fun m ↦ sub_nonneg.mpr (hmem m i).2) (fun m ↦ ?_) (hshrink i)
        linarith [(hmem m i).1]
      simpa using h0.add_const (eventTimes i)
    have hev_lt : ∀ᶠ m in F, r m i < t :=
      hright_tendsto.eventually (Iio_mem_nhds hlt)
    have havg : Filter.Tendsto
        (fun m ↦ (1 / (r m i - l m i)) * ∫ t' in l m i..r m i, k t' t (loc i) u)
        F (𝓝 (k (eventTimes i) t (loc i) u)) := by
      refine tendsto_windowAverage_fun_of_shrink
        (fun _ t' ↦ k t' t (loc i) u) (k (eventTimes i) t (loc i) u)
        (fun m ↦ l m i) (fun m ↦ r m i) (fun m ↦ hlr m i) (fun m ↦ hint m i) ?_
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont i) ε hε
      have hlen : ∀ᶠ m in F, r m i - l m i < δ := by
        filter_upwards [Metric.tendsto_nhds.mp (hshrink i) δ hδ] with m hm
        have hpos : 0 < r m i - l m i := sub_pos.mpr (hlr m i)
        simpa [Real.dist_eq, abs_of_pos hpos] using hm
      filter_upwards [hlen] with m hm t' ht'
      rw [Set.uIcc_of_le (hlr m i).le] at ht'
      have ht0 := hmem m i
      have hdist : dist t' (eventTimes i) < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht'.1, ht'.2, ht0.1, ht0.2]
      rw [Real.norm_eq_abs]
      exact (by simpa [Real.dist_eq] using hball hdist : |k t' t (loc i) u - _| < ε).le
    simp only [hlt, ↓reduceIte]
    refine havg.congr' ?_
    filter_upwards [hev_lt] with m hm
    simp only [hm, ↓reduceIte]
  · have hzero : ∀ m, (if r m i < t then
        (1 / (r m i - l m i)) * ∫ t' in l m i..r m i, k t' t (loc i) u else 0) = 0 := by
      intro m
      have hnot : ¬(r m i < t) := not_lt.mpr (heq ▸ (hmem m i).2)
      simp only [hnot, ↓reduceIte]
    simp_rw [hzero]
    simp only [heq, lt_irrefl, ↓reduceIte]
    exact tendsto_const_nhds
  · have hzero : ∀ m, (if r m i < t then
        (1 / (r m i - l m i)) * ∫ t' in l m i..r m i, k t' t (loc i) u else 0) = 0 := by
      intro m
      have hnot : ¬(r m i < t) := not_lt.mpr (hgt.le.trans (hmem m i).2)
      simp only [hnot, ↓reduceIte]
    simp_rw [hzero]
    simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact tendsto_const_nhds

/-- Time-quantized network influence kernel condition: on each causal grid rectangle
`I_i × I_j` (`i < j`), the continuous kernel `k t' t u' u` takes the constant value
`K i j u' u`. -/
def IsTimeQuantizedKernel {N V : ℕ} (h : ℝ) (k : ℝ → ℝ → Fin V → Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) : Prop :=
  ∀ (i j : Fin N), i < j → ∀ u' u : Fin V,
    ∀ t' ∈ Set.Ioc ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h),
    ∀ t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h),
      k t' t u' u = K i j u' u

/-- Equivalence characterization of `IsTimeQuantizedKernel`. -/
theorem isTimeQuantizedKernel_iff {N V : ℕ} (h : ℝ) (k : ℝ → ℝ → Fin V → Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) :
    IsTimeQuantizedKernel h k K ↔
      ∀ (i j : Fin N), i < j → ∀ u' u : Fin V,
        ∀ t' ∈ Set.Ioc ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h),
        ∀ t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h),
          k t' t u' u = K i j u' u :=
  Iff.rfl

/-- Discrete-time conditional intensity `Λ_j(u)` on grid bin `j` and node `u` induced by
baseline `μ`, quantized kernel `K`, event bin indices `eventIdx`, and event nodes `loc`. -/
def networkDiscreteIntensity {n N V : ℕ} (μ : Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) (eventIdx : Fin n → Fin N)
    (loc : Fin n → Fin V) (j : Fin N) (u : Fin V) : ℝ :=
  μ u + ∑ i ∈ Finset.univ.filter (fun i ↦ eventIdx i < j), K (eventIdx i) j (loc i) u

/-- Definitional unfolding of `networkDiscreteIntensity`. -/
theorem networkDiscreteIntensity_def {n N V : ℕ} (μ : Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) (eventIdx : Fin n → Fin N)
    (loc : Fin n → Fin V) (j : Fin N) (u : Fin V) :
    networkDiscreteIntensity μ K eventIdx loc j u =
      μ u + ∑ i ∈ Finset.univ.filter (fun i ↦ eventIdx i < j), K (eventIdx i) j (loc i) u :=
  rfl

/-- Quantized discrete-time network intensity identity: under unit-time alignment and a
time-quantized kernel `K`, the continuous-time kernel intensity `networkKernelIntensity` is
piecewise constant on each bin `I_j = (j * h, (j + 1) * h]` and equals
`networkDiscreteIntensity μ K eventIdx loc j u`. -/
theorem networkDiscreteIntensity_eq {n N V : ℕ} {h : ℝ} (hh : 0 < h)
    (μ : Fin V → ℝ) (k : ℝ → ℝ → Fin V → Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ)
    (eventIdx : Fin n → Fin N) (loc : Fin n → Fin V)
    (hquant : IsTimeQuantizedKernel h k K)
    {j : Fin N} {t : ℝ} (ht : t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h))
    (u : Fin V) :
    networkKernelIntensity μ k
        (fun i ↦ ((eventIdx i).1 : ℝ) * h) (fun i ↦ (((eventIdx i).1 : ℝ) + 1) * h)
        loc t u =
      networkDiscreteIntensity μ K eventIdx loc j u := by
  rw [networkKernelIntensity_def, networkDiscreteIntensity_def]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set a : ℝ := ((eventIdx i).1 : ℝ) * h
  set b : ℝ := (((eventIdx i).1 : ℝ) + 1) * h
  by_cases hij : eventIdx i < j
  · have hij_nat : (eventIdx i).1 + 1 ≤ j.1 := hij
    have hij_real : (((eventIdx i).1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast hij_nat
    have hbt : b < t := by
      have h1 : b ≤ (j.1 : ℝ) * h := mul_le_mul_of_nonneg_right hij_real hh.le
      exact lt_of_le_of_lt h1 ht.1
    simp only [hbt, hij, ↓reduceIte]
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    rw [intervalIntegral.integral_of_le hab]
    have hcongr : ∫ t' in Set.Ioc a b, k t' t (loc i) u =
        ∫ _ in Set.Ioc a b, K (eventIdx i) j (loc i) u :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        fun t' ht' ↦ hquant (eventIdx i) j hij (loc i) u t' ht' t ht
    rw [hcongr, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    have hba : b - a = h := by dsimp [a, b]; ring
    rw [hba]
    field_simp
  · have hji_nat : j.1 + 1 ≤ (eventIdx i).1 + 1 := Nat.succ_le_succ (Nat.not_lt.mp hij)
    have hji_real : (j.1 : ℝ) + 1 ≤ ((eventIdx i).1 : ℝ) + 1 := by exact_mod_cast hji_nat
    have htb : ¬ (b < t) := by
      have h1 : (((j.1 : ℝ) + 1) * h) ≤ b := mul_le_mul_of_nonneg_right hji_real hh.le
      exact not_lt.mpr (ht.2.trans h1)
    simp only [htb, hij, ↓reduceIte]

/-- Total discrete-time conditional intensity `bar_Λ_j = ∑ u, Λ_j(u)` at grid bin `j`. -/
def totalDiscreteNetworkIntensity {N V : ℕ} (Λ : Fin N → Fin V → ℝ) (j : Fin N) : ℝ :=
  ∑ u : Fin V, Λ j u

/-- Definitional unfolding of `totalDiscreteNetworkIntensity`. -/
theorem totalDiscreteNetworkIntensity_def {N V : ℕ} (Λ : Fin N → Fin V → ℝ) (j : Fin N) :
    totalDiscreteNetworkIntensity Λ j = ∑ u : Fin V, Λ j u :=
  rfl

@[simp]
theorem totalDiscreteNetworkIntensity_apply {N V : ℕ} (Λ : Fin N → Fin V → ℝ) (j : Fin N) :
    totalDiscreteNetworkIntensity Λ j = ∑ u : Fin V, Λ j u :=
  rfl

/-- Canonical piecewise-constant continuous-time intensity on `(0, N * h]` induced by
discrete intensities `Λ : Fin N → Fin V → ℝ`. -/
noncomputable def piecewiseNetworkIntensity {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (t : ℝ) (u : Fin V) : ℝ :=
  if ht : ∃ j : Fin N, t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) then
    Λ ht.choose u
  else 0

/-- Agreement of `piecewiseNetworkIntensity` with `Λ j u` on each grid bin `I_j` when `0 < h`. -/
theorem piecewiseNetworkIntensity_mem_Ioc {N V : ℕ} {h : ℝ} (hh : 0 < h)
    (Λ : Fin N → Fin V → ℝ) (j : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)) (u : Fin V) :
    piecewiseNetworkIntensity h Λ t u = Λ j u := by
  have hex : ∃ j' : Fin N, t ∈ Set.Ioc ((j'.1 : ℝ) * h) (((j'.1 : ℝ) + 1) * h) := ⟨j, ht⟩
  simp only [piecewiseNetworkIntensity, hex, ↓reduceDIte]
  congr 1
  have hj' := hex.choose_spec
  by_contra hne
  rcases Nat.lt_trichotomy hex.choose.1 j.1 with hlt | heq | hgt
  · have h1 : ((hex.choose.1 : ℝ) + 1) * h ≤ (j.1 : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
    linarith [hj'.2, ht.1]
  · exact hne (Fin.ext heq)
  · have h1 : ((j.1 : ℝ) + 1) * h ≤ (hex.choose.1 : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
    linarith [ht.2, hj'.1]

private lemma intervalIntegrable_piecewise_grid {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {c : Fin N → ℝ} {g : ℝ → ℝ}
    (hg : ∀ (j : Fin N) (t : ℝ), t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → g t = c j) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ N → IntervalIntegrable g volume ((a : ℝ) * h) ((b : ℝ) * h) := by
  intro a b hab hbN
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hab_lt
      have hbN' : b ≤ N := Nat.le_of_succ_le hbN
      have h1 := ih hab' hbN'
      have h2 : IntervalIntegrable g volume ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) := by
        have hle : (b : ℝ) * h ≤ (((b + 1 : ℕ) : ℝ) * h) := by
          push_cast
          nlinarith
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        have hconst : IntegrableOn (fun _ ↦ c ⟨b, hbN⟩)
            (Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
        push_cast at ht
        exact (hg ⟨b, hbN⟩ t ht).symm
      exact h1.trans h2

private lemma integral_piecewise_grid {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {c : Fin N → ℝ} {g : ℝ → ℝ}
    (hg : ∀ (j : Fin N) (t : ℝ), t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → g t = c j) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ N →
      ∫ t in (a : ℝ) * h..(b : ℝ) * h, g t =
        h * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b), c j := by
  intro a b hab hbN
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · rw [Finset.filter_false_of_mem (fun j _ (hj : b + 1 ≤ j.1 ∧ j.1 < b + 1) ↦ by omega)]
      simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hab_lt
      have hbN' : b ≤ N := Nat.le_of_succ_le hbN
      have hint1 := intervalIntegrable_piecewise_grid hh hg hab' hbN'
      have hint2 : IntervalIntegrable g volume ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) :=
        intervalIntegrable_piecewise_grid hh hg (Nat.le_succ b) hbN
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih hab' hbN']
      have hle : (b : ℝ) * h ≤ (((b + 1 : ℕ) : ℝ) * h) := by
        push_cast
        nlinarith
      have hint_step : ∫ t in (b : ℝ) * h..((b + 1 : ℕ) : ℝ) * h, g t = h * c ⟨b, hbN⟩ := by
        rw [intervalIntegral.integral_of_le hle]
        have hcongr : ∫ t in Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h), g t =
            ∫ _ in Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h), c ⟨b, hbN⟩ := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          push_cast at ht
          exact hg ⟨b, hbN⟩ t ht
        rw [hcongr, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
        push_cast
        ring
      have hfilter :
          Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b + 1) =
            insert ⟨b, hbN⟩ (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem :
          (⟨b, hbN⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b) := by
        simp
      rw [hint_step, hfilter, Finset.sum_insert hnotmem]
      ring

private lemma integral_exp_bin {a b B : ℝ} (hB : B ≠ 0) :
    ∫ t in a..b, Real.exp ((b - t) * B) = (Real.exp ((b - a) * B) - 1) / B := by
  set F : ℝ → ℝ := fun t ↦ -(1 / B) * Real.exp ((b - t) * B)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.exp ((b - t) * B)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ (b - x) * B) (-B) t := by
      have hsub : HasDerivAt (fun x ↦ b - x) (-1) t := (hasDerivAt_id t).const_sub b
      convert hsub.mul_const B using 1
      ring
    have h2 : HasDerivAt (fun x ↦ Real.exp ((b - x) * B))
        (Real.exp ((b - t) * B) * (-B)) t := h1.exp
    convert h2.const_mul (-(1 / B)) using 1
    field_simp
  have hcont_exp : Continuous (fun t ↦ Real.exp ((b - t) * B)) :=
    Continuous.rexp ((continuous_const.sub continuous_id).mul continuous_const)
  have hint : IntervalIntegrable (fun t ↦ Real.exp ((b - t) * B)) volume a b :=
    hcont_exp.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, zero_mul, Real.exp_zero]
  ring

/-- Discrete-time network log-likelihood identity: evaluating the continuous-time network
log-likelihood on an intensity `lam` piecewise constant equal to `Λ j u` on each bin
`I_j = (j * h, (j + 1) * h]` yields the closed-form discrete-time log-likelihood. -/
theorem networkDiscreteLogLikelihood_eq {n N V : ℕ} {h : ℝ} (hh : 0 < h)
    (eventIdx : Fin n → Fin N) (hevent : StrictMono eventIdx) (loc : Fin n → Fin V)
    (Λ : Fin N → Fin V → ℝ) (lam : ℝ → Fin V → ℝ)
    (hlam : ∀ (j : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → ∀ u : Fin V, lam t u = Λ j u)
    (hpos : ∀ k : Fin n, 0 < Λ (eventIdx k) (loc k))
    (htot : ∀ j : Fin N, 0 < totalDiscreteNetworkIntensity Λ j) :
    Real.log (networkContLikelihood ((N : ℝ) * h)
        (fun k ↦ ((eventIdx k).1 : ℝ) * h) (fun k ↦ (((eventIdx k).1 : ℝ) + 1) * h) loc lam) =
      (∑ k : Fin n, Real.log
        ((Real.exp (h * totalDiscreteNetworkIntensity Λ (eventIdx k)) - 1) *
          (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k)))) -
      h * ∑ j : Fin N, totalDiscreteNetworkIntensity Λ j := by
  let left : Fin n → ℝ := fun k ↦ ((eventIdx k).1 : ℝ) * h
  let right : Fin n → ℝ := fun k ↦ (((eventIdx k).1 : ℝ) + 1) * h
  have h0 : ∀ hn : 0 < n, 0 ≤ left ⟨0, hn⟩ := fun _ ↦ mul_nonneg (Nat.cast_nonneg _) hh.le
  have hlr : ∀ k : Fin n, left k < right k := fun k ↦ by dsimp [left, right]; linarith
  have hsep : ∀ k : ℕ, ∀ hk : k + 1 < n,
      right ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left ⟨k + 1, hk⟩ := by
    intro k hk
    have hlt : (eventIdx ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (eventIdx ⟨k + 1, hk⟩).1 :=
      hevent (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle : ((eventIdx ⟨k, Nat.lt_of_succ_lt hk⟩).1 : ℝ) + 1 ≤
        ((eventIdx ⟨k + 1, hk⟩).1 : ℝ) := by
      exact_mod_cast hlt
    exact mul_le_mul_of_nonneg_right hle hh.le
  have hTend : ∀ hn : 0 < n, right ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ (N : ℝ) * h := by
    intro hn
    have hle : ((eventIdx ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1 : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (eventIdx ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).2
    exact mul_le_mul_of_nonneg_right hle hh.le
  have hint : ∀ u : Fin V, IntervalIntegrable (fun t ↦ lam t u) volume 0 ((N : ℝ) * h) := by
    intro u
    have h0eq : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
    rw [h0eq]
    exact intervalIntegrable_piecewise_grid hh.le (fun j t ht ↦ hlam j t ht u) (Nat.zero_le N)
      le_rfl
  have hwin : ∀ k : Fin n,
      (∫ t in left k..right k,
        lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s)) =
      (Real.exp (h * totalDiscreteNetworkIntensity Λ (eventIdx k)) - 1) *
        (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k)) := by
    intro k
    set j := eventIdx k
    set B := totalDiscreteNetworkIntensity Λ j
    have hB_pos : 0 < B := htot j
    have hle : left k ≤ right k := (hlr k).le
    rw [intervalIntegral.integral_of_le hle]
    have hcongr : ∫ t in Set.Ioc (left k) (right k),
        lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s) =
        ∫ t in Set.Ioc (left k) (right k),
          Λ j (loc k) * Real.exp ((right k - t) * B) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hlam_t : lam t (loc k) = Λ j (loc k) := hlam j t ht (loc k)
      have htr : t ≤ right k := ht.2
      have hint_tr : ∫ s in t..right k, totalNetworkIntensity lam s = (right k - t) * B := by
        rw [intervalIntegral.integral_of_le htr]
        have hbar : ∫ s in Set.Ioc t (right k), totalNetworkIntensity lam s =
            ∫ _ in Set.Ioc t (right k), B := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_mem : s ∈ Set.Ioc (left k) (right k) := ⟨lt_trans ht.1 hs.1, hs.2⟩
          simp only [totalNetworkIntensity_def, B, totalDiscreteNetworkIntensity_def]
          exact Finset.sum_congr rfl fun v _ ↦ hlam j s hs_mem v
        rw [hbar, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le htr, smul_eq_mul]
      rw [hlam_t, hint_tr]
    rw [hcongr, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul]
    rw [integral_exp_bin hB_pos.ne']
    have hba : right k - left k = h := by dsimp [left, right]; ring
    rw [hba]
    dsimp only [B, j]
    ring
  have hpos_win : ∀ k : Fin n, 0 < ∫ t in left k..right k,
      lam t (loc k) * Real.exp (∫ s in t..right k, totalNetworkIntensity lam s) := by
    intro k
    rw [hwin k]
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hh (htot (eventIdx k)))))
      (div_pos (hpos k) (htot (eventIdx k)))
  rw [networkContLogLikelihood_eq left right loc lam h0 hlr hsep hTend hint hpos_win]
  simp_rw [hwin]
  have htot_int : ∫ s in (0 : ℝ)..(N : ℝ) * h, totalNetworkIntensity lam s =
      h * ∑ j : Fin N, totalDiscreteNetworkIntensity Λ j := by
    have h0eq : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
    rw [h0eq]
    have hg : ∀ (j : Fin N) (t : ℝ),
        t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) →
        totalNetworkIntensity lam t = totalDiscreteNetworkIntensity Λ j := by
      intro j t ht
      simp only [totalNetworkIntensity_def, totalDiscreteNetworkIntensity_def]
      exact Finset.sum_congr rfl fun u _ ↦ hlam j t ht u
    rw [integral_piecewise_grid hh.le hg (Nat.zero_le N) le_rfl]
    have hall : Finset.univ.filter (fun j : Fin N ↦ 0 ≤ j.1 ∧ j.1 < N) = Finset.univ := by
      ext j
      simp
    rw [hall]
  rw [htot_int]

/-- Discrete-time future interval prediction probability for an event at node `u` during
`(jl * h, jr * h]` given history ending at grid boundary `jn * h`. -/
noncomputable def networkFutureIntervalPred {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (jn jl jr : ℕ) (u : Fin V) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ jl ≤ j.1 ∧ j.1 < jr),
    (Λ j u / totalDiscreteNetworkIntensity Λ j) *
      (1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ j)) *
      Real.exp (-h * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < j.1),
        totalDiscreteNetworkIntensity Λ j')

/-- Definitional unfolding of `networkFutureIntervalPred`. -/
theorem networkFutureIntervalPred_def {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (jn jl jr : ℕ) (u : Fin V) :
    networkFutureIntervalPred h Λ jn jl jr u =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ jl ≤ j.1 ∧ j.1 < jr),
        (Λ j u / totalDiscreteNetworkIntensity Λ j) *
          (1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ j)) *
          Real.exp (-h * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < j.1),
            totalDiscreteNetworkIntensity Λ j') :=
  rfl

/-- Discrete-time future survival probability of having no event in `(jn * h, jl * h]`. -/
noncomputable def networkFutureSurvivalPred {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (jn jl : ℕ) : ℝ :=
  Real.exp (-h * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < jl),
    totalDiscreteNetworkIntensity Λ j')

/-- Definitional unfolding of `networkFutureSurvivalPred`. -/
theorem networkFutureSurvivalPred_def {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (jn jl : ℕ) :
    networkFutureSurvivalPred h Λ jn jl =
      Real.exp (-h * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < jl),
        totalDiscreteNetworkIntensity Λ j') :=
  rfl

/-- Discrete-time future survival probability identity on `(jn * h, jl * h]`. -/
theorem networkFutureSurvivalPred_eq {N V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (Λ : Fin N → Fin V → ℝ) (lam : ℝ → Fin V → ℝ)
    (hlam : ∀ (j : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → ∀ v : Fin V, lam t v = Λ j v)
    {jn jl : ℕ} (hjn : jn ≤ jl) (hjl : jl ≤ N) :
    Real.exp (-∫ s in (jn : ℝ) * h..(jl : ℝ) * h, totalNetworkIntensity lam s) =
      networkFutureSurvivalPred h Λ jn jl := by
  have hg : ∀ (j : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) →
      totalNetworkIntensity lam t = totalDiscreteNetworkIntensity Λ j := by
    intro j t ht
    simp only [totalNetworkIntensity_def, totalDiscreteNetworkIntensity_def]
    exact Finset.sum_congr rfl fun v _ ↦ hlam j t ht v
  rw [integral_piecewise_grid hh hg hjn hjl, networkFutureSurvivalPred_def]
  congr 1
  ring

private lemma integral_exp_neg_shift {a b B : ℝ} (hB : B ≠ 0) :
    ∫ t in a..b, Real.exp (-(t - a) * B) = (1 - Real.exp (-(b - a) * B)) / B := by
  set F : ℝ → ℝ := fun t ↦ -(1 / B) * Real.exp (-(t - a) * B)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-(t - a) * B)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ -(x - a) * B) (-B) t := by
      have hsub : HasDerivAt (fun x ↦ -(x - a)) (-1) t :=
        ((hasDerivAt_id t).sub_const a).neg
      convert hsub.mul_const B using 1
      ring
    have h2 : HasDerivAt (fun x ↦ Real.exp (-(x - a) * B))
        (Real.exp (-(t - a) * B) * (-B)) t := h1.exp
    convert h2.const_mul (-(1 / B)) using 1
    field_simp
  have hcont_exp : Continuous (fun t ↦ Real.exp (-(t - a) * B)) :=
    Continuous.rexp ((continuous_id.sub continuous_const).neg.mul continuous_const)
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-(t - a) * B)) volume a b :=
    hcont_exp.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, neg_zero, zero_mul, Real.exp_zero]
  ring

private lemma future_bin_integrable_and_integral {N V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (Λ : Fin N → Fin V → ℝ) (lam : ℝ → Fin V → ℝ)
    (hlam : ∀ (j : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → ∀ v : Fin V, lam t v = Λ j v)
    (htot : ∀ j : Fin N, 0 < totalDiscreteNetworkIntensity Λ j)
    (u : Fin V) {jn b : ℕ} (hjnb : jn ≤ b) (hbN : b < N) :
    IntervalIntegrable (fun t ↦
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s))
      volume ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) ∧
    (∫ t in (b : ℝ) * h..((b + 1 : ℕ) : ℝ) * h,
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s)) =
      (Λ ⟨b, hbN⟩ u / totalDiscreteNetworkIntensity Λ ⟨b, hbN⟩) *
        (1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ ⟨b, hbN⟩)) *
        Real.exp (-h * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < b),
          totalDiscreteNetworkIntensity Λ j') := by
  set j : Fin N := ⟨b, hbN⟩
  set B : ℝ := totalDiscreteNetworkIntensity Λ j
  set S : ℝ := ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ jn ≤ j'.1 ∧ j'.1 < b),
    totalDiscreteNetworkIntensity Λ j'
  have hg : ∀ (j' : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j'.1 : ℝ) * h) (((j'.1 : ℝ) + 1) * h) →
      totalNetworkIntensity lam t = totalDiscreteNetworkIntensity Λ j' := by
    intro j' t ht
    simp only [totalNetworkIntensity_def, totalDiscreteNetworkIntensity_def]
    exact Finset.sum_congr rfl fun v _ ↦ hlam j' t ht v
  have hint_jnb :
      IntervalIntegrable (totalNetworkIntensity lam) volume ((jn : ℝ) * h) ((b : ℝ) * h) :=
    intervalIntegrable_piecewise_grid hh hg hjnb hbN.le
  have hint_b1 : IntervalIntegrable (totalNetworkIntensity lam) volume
      ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) :=
    intervalIntegrable_piecewise_grid hh hg (Nat.le_succ b) hbN
  have hagree : ∀ t ∈ Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h),
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s) =
      Λ j u * Real.exp (-h * S) * Real.exp (-(t - (b : ℝ) * h) * B) := by
    intro t ht
    have ht' : t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) := by
      push_cast at ht
      exact ht
    have hlam_t : lam t u = Λ j u := hlam j t ht' u
    have hbt : (b : ℝ) * h ≤ t := ht.1.le
    have ht1 : t ≤ ((b + 1 : ℕ) : ℝ) * h := ht.2
    have hint_bt : IntervalIntegrable (totalNetworkIntensity lam) volume ((b : ℝ) * h) t :=
      hint_b1.mono_set (uIcc_subset_uIcc_of_le le_rfl hbt ht1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_jnb hint_bt
    have hint1 : ∫ s in (jn : ℝ) * h..(b : ℝ) * h, totalNetworkIntensity lam s = h * S :=
      integral_piecewise_grid hh hg hjnb hbN.le
    have hint2 : ∫ s in (b : ℝ) * h..t, totalNetworkIntensity lam s = (t - (b : ℝ) * h) * B := by
      rw [intervalIntegral.integral_of_le hbt]
      have hcongr : ∫ s in Set.Ioc ((b : ℝ) * h) t, totalNetworkIntensity lam s =
          ∫ _ in Set.Ioc ((b : ℝ) * h) t, B := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs' : s ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) := by
          push_cast at ht
          exact ⟨hs.1, hs.2.trans ht.2⟩
        exact hg j s hs'
      rw [hcongr, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hbt, smul_eq_mul]
    rw [hlam_t, ← hadd, hint1, hint2]
    have hexp_eq : Real.exp (-(h * S + (t - (b : ℝ) * h) * B)) =
        Real.exp (-h * S) * Real.exp (-(t - (b : ℝ) * h) * B) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp_eq]
    ring
  have hle : (b : ℝ) * h ≤ (((b + 1 : ℕ) : ℝ) * h) := by push_cast; nlinarith
  have hcont_rhs : Continuous (fun t : ℝ ↦
      Λ j u * Real.exp (-h * S) * Real.exp (-(t - (b : ℝ) * h) * B)) :=
    continuous_const.mul
      (Continuous.rexp ((continuous_id.sub continuous_const).neg.mul continuous_const))
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦
      Λ j u * Real.exp (-h * S) * Real.exp (-(t - (b : ℝ) * h) * B))
      volume ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) :=
    hcont_rhs.intervalIntegrable _ _
  have hint_lhs : IntervalIntegrable (fun t ↦
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s))
      volume ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint_rhs |>.congr_fun
      (fun t ht ↦ (hagree t ht).symm) measurableSet_Ioc
  refine ⟨hint_lhs, ?_⟩
  rw [intervalIntegral.integral_of_le hle]
  have hcongr_int : ∫ t in Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h),
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s) =
      ∫ t in Set.Ioc ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h),
        Λ j u * Real.exp (-h * S) * Real.exp (-(t - (b : ℝ) * h) * B) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hagree
  rw [hcongr_int, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul]
  rw [integral_exp_neg_shift (htot j).ne']
  have hsub : (((b + 1 : ℕ) : ℝ) * h) - (b : ℝ) * h = h := by push_cast; ring
  rw [hsub]
  dsimp only [B, j, S]
  ring

/-- Discrete-time future interval prediction identity on `(jl * h, jr * h]` given history
ending at grid boundary `jn * h` (`jn ≤ jl ≤ jr ≤ N`). -/
theorem networkFutureIntervalPred_eq {N V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (Λ : Fin N → Fin V → ℝ) (lam : ℝ → Fin V → ℝ)
    (hlam : ∀ (j : Fin N) (t : ℝ),
      t ∈ Set.Ioc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) → ∀ v : Fin V, lam t v = Λ j v)
    (htot : ∀ j : Fin N, 0 < totalDiscreteNetworkIntensity Λ j)
    {jn jl jr : ℕ} (hjn : jn ≤ jl) (hjl : jl ≤ jr) (hjr : jr ≤ N) (u : Fin V) :
    (∫ t in (jl : ℝ) * h..(jr : ℝ) * h,
      lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s)) =
      networkFutureIntervalPred h Λ jn jl jr u := by
  have hind : ∀ {b : ℕ}, jl ≤ b → b ≤ N →
      IntervalIntegrable (fun t ↦
        lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s))
        volume ((jl : ℝ) * h) ((b : ℝ) * h) ∧
      (∫ t in (jl : ℝ) * h..(b : ℝ) * h,
        lam t u * Real.exp (-∫ s in (jn : ℝ) * h..t, totalNetworkIntensity lam s)) =
        networkFutureIntervalPred h Λ jn jl b u := by
    intro b hjb hbN
    induction b with
    | zero =>
      obtain rfl : jl = 0 := by omega
      simp [networkFutureIntervalPred]
    | succ b ih =>
      rcases eq_or_lt_of_le hjb with rfl | hjb_lt
      · rw [networkFutureIntervalPred,
          Finset.filter_false_of_mem
            (fun j _ (hj : (b + 1) ≤ j.1 ∧ j.1 < (b + 1)) ↦ by omega)]
        simp
      · have hjb' : jl ≤ b := Nat.lt_succ_iff.mp hjb_lt
        have hbN' : b ≤ N := Nat.le_of_succ_le hbN
        obtain ⟨hint1, heq1⟩ := ih hjb' hbN'
        obtain ⟨hint2, heq2⟩ := future_bin_integrable_and_integral hh Λ lam hlam htot u
          (hjn.trans hjb') hbN
        refine ⟨hint1.trans hint2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2]
        simp only [networkFutureIntervalPred_def]
        have hfilter :
            Finset.univ.filter (fun j : Fin N ↦ jl ≤ j.1 ∧ j.1 < b + 1) =
              insert ⟨b, hbN⟩ (Finset.univ.filter (fun j : Fin N ↦ jl ≤ j.1 ∧ j.1 < b)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨b, hbN⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ jl ≤ j.1 ∧ j.1 < b) := by
          simp
        rw [hfilter, Finset.sum_insert hnotmem, add_comm]
  exact (hind hjl hjr).2

end DiscreteTimeNetwork

end Papers.arxiv_2411_02694
