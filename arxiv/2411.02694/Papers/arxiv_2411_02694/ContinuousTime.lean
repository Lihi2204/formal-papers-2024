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

public import TauCeti.Probability.Hazard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuous-Time Point Processes with Event Time Uncertainty

This module formalizes the continuous-time point process model with arbitrary-length event
uncertainty windows from Section 2 and Section 3.1 of Cheng, Gong, and Xie, *"Point processes with
event time uncertainty"* (`arXiv:2411.02694v1`).

## Main declarations

* `Papers.arxiv_2411_02694.UncertainEventWindows`: sequence of `n` non-overlapping half-open
  uncertainty windows `Δ_k = (Δ_k^l, Δ_k^r] ⊆ [0, T]`, together with `windowLength`, `prevRight`,
  and `lastRight`.
* `Papers.arxiv_2411_02694.survivalFromHazard`: conditional survival function
  `S_k(t) = exp (-∫ s in a..t, h s)` from the hazard rate `h`, with derivative identity
  `hasDerivAt_survivalFromHazard` and reconstruction theorems `survival_eq_survivalFromHazard` and
  `one_sub_cdf_eq_mul_survivalFromHazard`.
* `Papers.arxiv_2411_02694.windowEventProb`: conditional probability
  `S_k(Δ_k^l) - S_k(Δ_k^r)` that the `k`-th event falls in `(Δ_k^l, Δ_k^r]`, and factorization
  `windowEventProb_eq_exp_mul_sub_one`.
* `Papers.arxiv_2411_02694.piecewiseHazard`: piecewise intensity function `λ(t)` formed by
  concatenating per-interval hazard functions `h_k` on `(Δ_{k-1}^r, Δ_k^r]` and `(Δ_n^r, T]`.
* `Papers.arxiv_2411_02694.prob_inter_eq_prod_of_cond`,
  `Papers.arxiv_2411_02694.prob_inter_eq_prod_of_condExp`, and
  `Papers.arxiv_2411_02694.prob_uncertainWindowEvents_eq_contTimeLikelihood`: chain rules
  multiplying sequential conditional probabilities into the joint event probability.
* `Papers.arxiv_2411_02694.contTimeLikelihood`,
  `Papers.arxiv_2411_02694.contTimeLogLikelihood`, and
  `Papers.arxiv_2411_02694.logLikelihood_timeOnly_eq`: continuous-time likelihood and
  log-likelihood identities for time-uncertain point processes.
* `Papers.arxiv_2411_02694.contTimeKernelIntensity`,
  `Papers.arxiv_2411_02694.stationaryKernel`,
  `Papers.arxiv_2411_02694.classicalHawkesIntensity`, and
  `Papers.arxiv_2411_02694.tendsto_contTimeKernelIntensity_of_shrink`: influence-kernel
  parameterization, stationary specialization, and convergence to the classical time-certain Hawkes
  intensity as uncertainty windows shrink to exact event timestamps.
* `Papers.arxiv_2411_02694.exists_contTimeLogLikelihood_witness`: explicit positive-likelihood
  witness on `n = 2` windows in `[0, 4]`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
* Section 2.1, `\label{eq:lambda-kernel-old-hawkes}` (Eq. 6): `classicalHawkesIntensity`.
* Section 3.1, `\label{event_uq}` (Eq. 10) & `\label{assump:disjoint_Delta}` (Assumption 1):
  `UncertainEventWindows` and `UncertainEventWindows.interval`.
* Section 3.1, `\label{eq:def-calL-time-uncert}`–`\label{eq:def-lambdat-time-only}` (Eqs. 11–16):
  `uncertainHistoryFiltration`, `prob_inter_eq_prod_of_cond`, `prob_inter_eq_prod_of_condExp`,
  `survivalFromHazard`, `hasDerivAt_survivalFromHazard`, `survival_eq_survivalFromHazard`, and
  `piecewiseHazard`.
* Section 3.1 & Appendix A, `\label{eq:Pr-Deltak-time-only}`: `windowEventProb` and
  `windowEventProb_eq_exp_mul_sub_one`.
* Section 3.1 & Appendix A,
  `\label{eq:likelihood-1}` (Lemma 3.1): `contTimeLikelihood`, `contTimeLogLikelihood`,
  `contTimeLikelihood_eq_prod_mul_exp`, and `logLikelihood_timeOnly_eq`.
* Section 3.1, `\label{eq:lambda-phi-cont-time-uncert}` (Eq. 18) & `\label{rk:stationary-kernel}`
  (Remarks 3.1–3.2): `contTimeKernelIntensity`, `tendsto_contTimeKernelIntensity_of_shrink`,
  `stationaryKernel`, and `contTimeKernelIntensity_stationary`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2411_02694

variable {n : ℕ} {T : ℝ}

/-! ### Non-overlapping uncertain event windows -/

/-- A sequence of `n` non-overlapping uncertain event windows `Δ_k = (left k, right k]`
contained in `[0, T]`. Each window `Δ_k` has strictly positive length (`left k < right k`) and
consecutive windows satisfy `right k ≤ left (k + 1)`. -/
@[ext]
structure UncertainEventWindows (n : ℕ) (T : ℝ) where
  /-- Left endpoint `Δ_k^l` of the `k`-th event uncertainty window. -/
  left : Fin n → ℝ
  /-- Right endpoint `Δ_k^r` of the `k`-th event uncertainty window. -/
  right : Fin n → ℝ
  /-- Each uncertainty window `(left k, right k]` has strictly positive length. -/
  left_lt_right : ∀ k, left k < right k
  /-- The first uncertainty window starts at or after time `0`. -/
  first_nonneg : ∀ h : 0 < n, 0 ≤ left ⟨0, h⟩
  /-- Consecutive uncertainty windows do not overlap: `right k ≤ left (k + 1)`. -/
  nonoverlapping : ∀ k : ℕ, ∀ hk : k + 1 < n,
    right ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ left ⟨k + 1, hk⟩
  /-- The last uncertainty window ends at or before the horizon `T`. -/
  last_le : ∀ h : 0 < n, right ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T

namespace UncertainEventWindows

/-- The half-open event uncertainty interval `(left k, right k]`. -/
def interval (w : UncertainEventWindows n T) (k : Fin n) : Set ℝ :=
  Set.Ioc (w.left k) (w.right k)

@[simp, grind =]
theorem mem_interval_iff (w : UncertainEventWindows n T) (k : Fin n) (t : ℝ) :
    t ∈ w.interval k ↔ w.left k < t ∧ t ≤ w.right k :=
  Iff.rfl

/-- Length `|Δ_k| = right k - left k` of the `k`-th event uncertainty window. -/
def windowLength (w : UncertainEventWindows n T) (k : Fin n) : ℝ :=
  w.right k - w.left k

theorem windowLength_def (w : UncertainEventWindows n T) (k : Fin n) :
    w.windowLength k = w.right k - w.left k :=
  rfl

/-- Every event uncertainty window has strictly positive length. -/
theorem windowLength_pos (w : UncertainEventWindows n T) (k : Fin n) :
    0 < w.windowLength k :=
  sub_pos.mpr (w.left_lt_right k)

theorem windowLength_ne_zero (w : UncertainEventWindows n T) (k : Fin n) :
    w.windowLength k ≠ 0 :=
  (w.windowLength_pos k).ne'

/-- Right endpoint `Δ_{k-1}^r` of the preceding window, with `prevRight 0 = 0`. -/
def prevRight (w : UncertainEventWindows n T) (k : Fin n) : ℝ :=
  if (k : ℕ) = 0 then 0 else
    w.right ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

@[simp]
theorem prevRight_zero {m : ℕ} (w : UncertainEventWindows (m + 1) T) :
    w.prevRight 0 = 0 := by
  simp [prevRight]

@[simp]
theorem prevRight_succ {m : ℕ} (w : UncertainEventWindows (m + 1) T) (k : Fin m) :
    w.prevRight k.succ = w.right k.castSucc := by
  simp [prevRight]
  rfl

theorem prevRight_of_pos (w : UncertainEventWindows n T) (k : Fin n) (hk : 0 < (k : ℕ)) :
    w.prevRight k = w.right ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ := by
  simp [prevRight, hk.ne']

/-- By non-overlapping of consecutive windows and `0 ≤ left 0`, `prevRight k ≤ left k`. -/
theorem prevRight_le_left (w : UncertainEventWindows n T) (k : Fin n) :
    w.prevRight k ≤ w.left k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simpa [prevRight] using w.first_nonneg hk
  | succ m =>
    simpa [prevRight] using w.nonoverlapping m hk

/-- Strictly positive gap `prevRight k < right k` across each window interval. -/
theorem prevRight_lt_right (w : UncertainEventWindows n T) (k : Fin n) :
    w.prevRight k < w.right k :=
  (w.prevRight_le_left k).trans_lt (w.left_lt_right k)

/-- Right endpoint `Δ_n^r` of the final uncertainty window, or `0` when `n = 0`. -/
def lastRight (w : UncertainEventWindows n T) : ℝ :=
  if h : n = 0 then 0 else w.right ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

@[simp]
theorem lastRight_zero (w : UncertainEventWindows 0 T) : w.lastRight = 0 := by
  simp [lastRight]

@[simp]
theorem lastRight_succ {m : ℕ} (w : UncertainEventWindows (m + 1) T) :
    w.lastRight = w.right ⟨m, Nat.lt_succ_self m⟩ := by
  simp [lastRight]

/-- When `0 ≤ T`, the final window right endpoint satisfies `lastRight ≤ T`. -/
theorem lastRight_le (w : UncertainEventWindows n T) (hT : 0 ≤ T) : w.lastRight ≤ T := by
  cases n with
  | zero => simpa using hT
  | succ m => simpa using w.last_le (Nat.succ_pos m)

/-- Monotonicity of right endpoints along window indices. -/
theorem right_mono (w : UncertainEventWindows n T) {i j : Fin n} (hij : i ≤ j) :
    w.right i ≤ w.right j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing i j with
  | zero =>
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    exact le_rfl
  | succ m ih =>
    have hi' : (i : ℕ) + 1 < n := by omega
    let i' : Fin n := ⟨(i : ℕ) + 1, hi'⟩
    have hstep : w.right i ≤ w.right i' :=
      (w.nonoverlapping i.val hi').trans (w.left_lt_right i').le
    exact hstep.trans (ih (Fin.le_def.mpr (by simp [i']; omega)) (by simp [i']; omega))

/-- Every window right endpoint is bounded above by `lastRight`. -/
theorem right_le_lastRight (w : UncertainEventWindows n T) (k : Fin n) :
    w.right k ≤ w.lastRight := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [lastRight_succ]
    exact w.right_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp k.isLt))

/-- Every window left endpoint is nonnegative. -/
theorem nonneg_left (w : UncertainEventWindows n T) (k : Fin n) : 0 ≤ w.left k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    exact w.first_nonneg hk
  | succ m =>
    have h0n : 0 < n := Nat.lt_trans (Nat.zero_lt_succ m) hk
    have h0 : 0 ≤ w.right ⟨0, h0n⟩ :=
      (w.first_nonneg h0n).trans (w.left_lt_right ⟨0, h0n⟩).le
    have hm : w.right ⟨0, h0n⟩ ≤ w.right ⟨m, Nat.lt_of_succ_lt hk⟩ :=
      w.right_mono (Fin.le_def.mpr (Nat.zero_le m))
    exact (h0.trans hm).trans (w.nonoverlapping m hk)

/-- Every window right endpoint is nonnegative. -/
theorem nonneg_right (w : UncertainEventWindows n T) (k : Fin n) : 0 ≤ w.right k :=
  (w.nonneg_left k).trans (w.left_lt_right k).le

/-- Every preceding right endpoint `prevRight k` is nonnegative. -/
theorem nonneg_prevRight (w : UncertainEventWindows n T) (k : Fin n) : 0 ≤ w.prevRight k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simp [prevRight]
  | succ m =>
    rw [prevRight_of_pos w ⟨m + 1, hk⟩ (Nat.succ_pos m)]
    exact w.nonneg_right _

/-- The final window right endpoint `lastRight` is nonnegative. -/
theorem nonneg_lastRight (w : UncertainEventWindows n T) : 0 ≤ w.lastRight := by
  cases n with
  | zero => simp
  | succ m =>
    rw [lastRight_succ]
    exact w.nonneg_right _

/-- Every window right endpoint is bounded above by the horizon `T`. -/
theorem right_le (w : UncertainEventWindows n T) (k : Fin n) : w.right k ≤ T := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hk : k ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt)
  exact (w.right_mono hk).trans (w.last_le hn)

/-- Every window left endpoint is bounded above by the horizon `T`. -/
theorem left_le (w : UncertainEventWindows n T) (k : Fin n) : w.left k ≤ T :=
  (w.left_lt_right k).le.trans (w.right_le k)

/-- Distinct uncertainty windows `interval i` and `interval j` are pairwise disjoint. -/
theorem pairwiseDisjoint_interval (w : UncertainEventWindows n T) :
    Set.PairwiseDisjoint Set.univ w.interval := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hle : w.right i ≤ w.left j := by
      rcases j with ⟨j, hj⟩
      cases j with
      | zero => exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
      | succ m =>
        have him : i ≤ ⟨m, Nat.lt_of_succ_lt hj⟩ :=
          Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt))
        exact (w.right_mono him).trans (w.nonoverlapping m hj)
    exact Set.Ioc_disjoint_Ioc_of_le hle
  · have hle : w.right j ≤ w.left i := by
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
      | succ m =>
        have hjm : j ≤ ⟨m, Nat.lt_of_succ_lt hi⟩ :=
          Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt))
        exact (w.right_mono hjm).trans (w.nonoverlapping m hi)
    exact (Set.Ioc_disjoint_Ioc_of_le hle).symm

end UncertainEventWindows

/-! ### Survival, hazard, and piecewise intensity -/

/-- Conditional survival function `S(t) = exp (-∫ s in a..t, h s)` starting from `S(a) = 1`
for a hazard rate function `h : ℝ → ℝ`. -/
noncomputable def survivalFromHazard (a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in a..t, h s)

theorem survivalFromHazard_def (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    survivalFromHazard a h t = Real.exp (-∫ s in a..t, h s) :=
  rfl

/-- At the left endpoint `a`, the conditional survival function equals `1`. -/
@[simp]
theorem survivalFromHazard_self (a : ℝ) (h : ℝ → ℝ) : survivalFromHazard a h a = 1 := by
  simp [survivalFromHazard]

/-- The survival function `survivalFromHazard a h t` is strictly positive everywhere. -/
theorem survivalFromHazard_pos (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    0 < survivalFromHazard a h t :=
  Real.exp_pos _

/-- Differential equation `S'(t) = -h(t) * S(t)` satisfied by `S = survivalFromHazard a h` at
any continuity point `t` of `h`. -/
theorem hasDerivAt_survivalFromHazard {a t : ℝ} {h : ℝ → ℝ}
    (hint : IntervalIntegrable h volume a t)
    (hmeas : StronglyMeasurableAtFilter h (𝓝 t))
    (hc : ContinuousAt h t) :
    HasDerivAt (survivalFromHazard a h) (-h t * survivalFromHazard a h t) t := by
  have hI : HasDerivAt (fun u => ∫ s in a..u, h s) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hc
  have hexp : HasDerivAt (fun u => Real.exp (-∫ s in a..u, h s))
      (Real.exp (-∫ s in a..t, h s) * -h t) t :=
    hI.fun_neg.exp
  have hmul : Real.exp (-∫ s in a..t, h s) * -h t = -h t * survivalFromHazard a h t := by
    rw [survivalFromHazard]
    ring
  rw [hmul] at hexp
  exact hexp

/-- Differential equation `S'(t) = -h(t) * S(t)` for a globally continuous hazard rate `h`. -/
theorem hasDerivAt_survivalFromHazard_of_continuous {a t : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) :
    HasDerivAt (survivalFromHazard a h) (-h t * survivalFromHazard a h t) t :=
  hasDerivAt_survivalFromHazard (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- General reconstruction of a positive absolutely continuous survival function `S` from its
hazard rate `h` via `S'(t) = -h(t) * S(t)`: `S x = S a * survivalFromHazard a h x`. -/
theorem survival_eq_mul_survivalFromHazard {S h : ℝ → ℝ} {a x : ℝ}
    (hS : AbsolutelyContinuousOnInterval S a x) (hpos : ∀ t ∈ uIcc a x, 0 < S t)
    (hderiv : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt S (-h t * S t) t) :
    S x = S a * survivalFromHazard a h x := by
  have hderiv' : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt S (-(h t * S t)) t := by
    filter_upwards [hderiv] with t ht hmem
    simpa [neg_mul] using ht hmem
  have hrec := (TauCeti.Probability.survival_eq_exp_integral_hazard hS hpos hderiv').2
  have hcongr : ∫ t in a..x, (h t * S t) / S t = ∫ t in a..x, h t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact mul_div_cancel_right₀ (h t) (hpos t ht).ne'
  rw [hrec, hcongr, survivalFromHazard]

/-- Uniqueness / reconstruction of a conditional survival function `S` with `S a = 1` and
`S'(t) = -h(t) * S(t)` almost everywhere: `S x = survivalFromHazard a h x`. -/
theorem survival_eq_survivalFromHazard {S h : ℝ → ℝ} {a x : ℝ}
    (hS : AbsolutelyContinuousOnInterval S a x) (hpos : ∀ t ∈ uIcc a x, 0 < S t)
    (ha : S a = 1) (hderiv : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt S (-h t * S t) t) :
    S x = survivalFromHazard a h x := by
  rw [survival_eq_mul_survivalFromHazard hS hpos hderiv, ha, one_mul]

/-- Bridge to `TauCeti.Probability.one_sub_cdf_eq_mul_exp_neg_integral`: for a law `μ` on `ℝ`
with an absolutely continuous cdf and derivative `f` almost everywhere on `uIoc a x`, the survival
function `1 - cdf μ` is reconstructed from the hazard rate `t ↦ f t / (1 - cdf μ t)`. -/
theorem one_sub_cdf_eq_mul_survivalFromHazard {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x) (hS : ∀ t ∈ uIcc a x, cdf μ t < 1)
    (hf : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    1 - cdf μ x =
      (1 - cdf μ a) * survivalFromHazard a (fun t => f t / (1 - cdf μ t)) x :=
  TauCeti.Probability.one_sub_cdf_eq_mul_exp_neg_integral hac hS hf

/-- Specialization of `one_sub_cdf_eq_mul_survivalFromHazard` when `cdf μ a = 0`. -/
theorem one_sub_cdf_eq_survivalFromHazard {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x) (hS : ∀ t ∈ uIcc a x, cdf μ t < 1)
    (ha : cdf μ a = 0) (hf : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    1 - cdf μ x = survivalFromHazard a (fun t => f t / (1 - cdf μ t)) x := by
  rw [one_sub_cdf_eq_mul_survivalFromHazard hac hS hf, ha, sub_zero, one_mul]

/-- Conditional probability `S(l) - S(r)` that an event with hazard rate `lam` starting from
`a` occurs in the half-open window `(l, r]`. -/
noncomputable def windowEventProb (a l r : ℝ) (lam : ℝ → ℝ) : ℝ :=
  survivalFromHazard a lam l - survivalFromHazard a lam r

theorem windowEventProb_def (a l r : ℝ) (lam : ℝ → ℝ) :
    windowEventProb a l r lam = survivalFromHazard a lam l - survivalFromHazard a lam r :=
  rfl

/-- Factorization of the conditional window event probability: for `a ≤ l ≤ r`,
`windowEventProb a l r lam = exp (-∫ s in a..r, lam s) * (exp (∫ s in l..r, lam s) - 1)`. -/
theorem windowEventProb_eq_exp_mul_sub_one {a l r : ℝ} {lam : ℝ → ℝ}
    (hal : a ≤ l) (hlr : l ≤ r) (hlam : IntervalIntegrable lam volume a r) :
    windowEventProb a l r lam =
      Real.exp (-∫ s in a..r, lam s) * (Real.exp (∫ s in l..r, lam s) - 1) := by
  have hl_mem : l ∈ [[a, r]] := (uIcc_of_le (hal.trans hlr)).symm ▸ ⟨hal, hlr⟩
  have h_al : IntervalIntegrable lam volume a l := hlam.mono_set (uIcc_subset_uIcc_left hl_mem)
  have h_lr : IntervalIntegrable lam volume l r := hlam.mono_set (uIcc_subset_uIcc_right hl_mem)
  have hsplit : (∫ s in a..l, lam s) + (∫ s in l..r, lam s) = ∫ s in a..r, lam s :=
    intervalIntegral.integral_add_adjacent_intervals h_al h_lr
  have hexp_l :
      Real.exp (-∫ s in a..l, lam s) =
        Real.exp (-∫ s in a..r, lam s) * Real.exp (∫ s in l..r, lam s) := by
    rw [← Real.exp_add]
    congr 1
    linarith [hsplit]
  rw [windowEventProb, survivalFromHazard, survivalFromHazard, hexp_l]
  ring

/-- Positivity of `windowEventProb a l r lam` when `a ≤ l ≤ r` and the cumulative hazard
over `(l, r]` is strictly positive. -/
theorem windowEventProb_pos {a l r : ℝ} {lam : ℝ → ℝ}
    (hal : a ≤ l) (hlr : l ≤ r) (hlam : IntervalIntegrable lam volume a r)
    (hpos : 0 < ∫ s in l..r, lam s) :
    0 < windowEventProb a l r lam := by
  rw [windowEventProb_eq_exp_mul_sub_one hal hlr hlam]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))

/-- Piecewise continuous-time intensity function `λ(t)` obtained by piecing together per-interval
hazard functions `h k` on `(prevRight k, right k]` for `k : Fin n` and `h (Fin.last n)` on
`(lastRight, T]`. -/
noncomputable def piecewiseHazard (w : UncertainEventWindows n T) (h : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (∑ k : Fin n, Set.indicator (Set.Ioc (w.prevRight k) (w.right k)) (h k.castSucc) t) +
    Set.indicator (Set.Ioc w.lastRight T) (h (Fin.last n)) t

private theorem prevRight_le_right_of_lt (w : UncertainEventWindows n T) {j k : Fin n}
    (hjk : j < k) : w.right j ≤ w.prevRight k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => exact absurd (Fin.lt_def.mp hjk) (Nat.not_lt_zero _)
  | succ m =>
    rw [w.prevRight_of_pos ⟨m + 1, hk⟩ (Nat.succ_pos m)]
    exact w.right_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hjk)))

/-- On each event interval `(prevRight k, right k]`, `piecewiseHazard w h` coincides with
`h k.castSucc`. -/
theorem piecewiseHazard_eq_of_mem_Ioc (w : UncertainEventWindows n T) (h : Fin (n + 1) → ℝ → ℝ)
    (k : Fin n) {t : ℝ} (ht : t ∈ Set.Ioc (w.prevRight k) (w.right k)) :
    piecewiseHazard w h t = h k.castSucc t := by
  have hlast : t ∉ Set.Ioc w.lastRight T := by
    intro hmem
    exact absurd ((hmem.1.trans_le ht.2).trans_le (w.right_le_lastRight k)) (lt_irrefl _)
  have hsum :
      (∑ j : Fin n, Set.indicator (Set.Ioc (w.prevRight j) (w.right j)) (h j.castSucc) t) =
        h k.castSucc t := by
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem ht (h k.castSucc)
    · intro j _ hjne
      apply Set.indicator_of_notMem
      intro hmem
      rcases lt_or_gt_of_ne hjne with hlt | hlt
      · exact absurd ((ht.1.trans_le hmem.2).trans_le (prevRight_le_right_of_lt w hlt))
          (lt_irrefl _)
      · exact absurd ((hmem.1.trans_le ht.2).trans_le (prevRight_le_right_of_lt w hlt))
          (lt_irrefl _)
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  rw [piecewiseHazard, hsum, Set.indicator_of_notMem hlast, add_zero]

/-- On the post-event tail interval `(lastRight, T]`, `piecewiseHazard w h` coincides with
`h (Fin.last n)`. -/
theorem piecewiseHazard_eq_last_of_mem_Ioc (w : UncertainEventWindows n T)
    (h : Fin (n + 1) → ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioc w.lastRight T) :
    piecewiseHazard w h t = h (Fin.last n) t := by
  have hsum :
      (∑ j : Fin n, Set.indicator (Set.Ioc (w.prevRight j) (w.right j)) (h j.castSucc) t) = 0 := by
    refine Finset.sum_eq_zero fun j _ =>
      Set.indicator_of_notMem (fun (hmem : t ∈ Set.Ioc (w.prevRight j) (w.right j)) =>
        absurd ((ht.1.trans_le hmem.2).trans_le (w.right_le_lastRight j)) (lt_irrefl _))
        (h j.castSucc)
  rw [piecewiseHazard, hsum, zero_add, Set.indicator_of_mem ht (h (Fin.last n))]

/-- The interval integral of `piecewiseHazard w h` over `(prevRight k, right k]` equals that of
`h k.castSucc`. -/
theorem intervalIntegral_piecewiseHazard_window (w : UncertainEventWindows n T)
    (h : Fin (n + 1) → ℝ → ℝ) (k : Fin n) :
    ∫ s in w.prevRight k..w.right k, piecewiseHazard w h s =
      ∫ s in w.prevRight k..w.right k, h k.castSucc s := by
  have hle : w.prevRight k ≤ w.right k := (w.prevRight_lt_right k).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    (fun s hs => piecewiseHazard_eq_of_mem_Ioc w h k hs)

/-- The interval integral of `piecewiseHazard w h` over `(left k, right k]` equals that of
`h k.castSucc`. -/
theorem intervalIntegral_piecewiseHazard_subwindow (w : UncertainEventWindows n T)
    (h : Fin (n + 1) → ℝ → ℝ) (k : Fin n) :
    ∫ s in w.left k..w.right k, piecewiseHazard w h s =
      ∫ s in w.left k..w.right k, h k.castSucc s := by
  have hle : w.left k ≤ w.right k := (w.left_lt_right k).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact piecewiseHazard_eq_of_mem_Ioc w h k ⟨(w.prevRight_le_left k).trans_lt hs.1, hs.2⟩

/-- When `0 ≤ T`, the interval integral of `piecewiseHazard w h` over `(lastRight, T]` equals that
of `h (Fin.last n)`. -/
theorem intervalIntegral_piecewiseHazard_tail (w : UncertainEventWindows n T)
    (h : Fin (n + 1) → ℝ → ℝ) (hT : 0 ≤ T) :
    ∫ s in w.lastRight..T, piecewiseHazard w h s =
      ∫ s in w.lastRight..T, h (Fin.last n) s := by
  have hle : w.lastRight ≤ T := w.lastRight_le hT
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    (fun s hs => piecewiseHazard_eq_last_of_mem_Ioc w h hs)

private theorem intervalIntegrable_indicator {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hf : IntervalIntegrable f volume a b) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) volume a b :=
  ⟨hf.1.indicator hs, hf.2.indicator hs⟩

private theorem intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- If each piece `h j` is interval integrable on `[0, T]`, then `piecewiseHazard w h` is
interval integrable on `[0, T]`. -/
theorem intervalIntegrable_piecewiseHazard (w : UncertainEventWindows n T)
    (h : Fin (n + 1) → ℝ → ℝ) (hint : ∀ j : Fin (n + 1), IntervalIntegrable (h j) volume 0 T) :
    IntervalIntegrable (piecewiseHazard w h) volume 0 T := by
  have hsum : IntervalIntegrable
      (fun t => ∑ k : Fin n, Set.indicator (Set.Ioc (w.prevRight k) (w.right k))
        (h k.castSucc) t) volume 0 T :=
    intervalIntegrable_finsetSum Finset.univ
      fun k _ => intervalIntegrable_indicator (hint k.castSucc) measurableSet_Ioc
  exact hsum.add (intervalIntegrable_indicator (hint (Fin.last n)) measurableSet_Ioc)

/-! ### Filtered conditional probability chain rule -/

private def prefixInter {Ω : Type*} {m : ℕ} (E : Fin m → Set Ω) (r : ℕ) : Set Ω :=
  ⋂ j : Fin m, if (j : ℕ) < r then E j else Set.univ

private theorem measurableSet_prefixInter {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (E : Fin m → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (r : ℕ) :
    MeasurableSet (prefixInter E r) := by
  refine MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact hE j
  · exact MeasurableSet.univ

private theorem prefixInter_zero {Ω : Type*} {m : ℕ} (E : Fin m → Set Ω) :
    prefixInter E 0 = Set.univ := by
  ext ω
  simp [prefixInter]

private theorem prefixInter_succ {Ω : Type*} {m : ℕ} (E : Fin m → Set Ω) (r : ℕ) (hr : r < m) :
    prefixInter E (r + 1) = prefixInter E r ∩ E ⟨r, hr⟩ := by
  ext ω
  simp only [prefixInter, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · split_ifs with hj
      · have hj' : (j : ℕ) < r + 1 := Nat.lt_succ_of_lt hj
        simpa [hj'] using h j
      · exact Set.mem_univ ω
    · have hr' : (⟨r, hr⟩ : Fin m).val < r + 1 := Nat.lt_succ_self r
      simpa [hr'] using h ⟨r, hr⟩
  · rintro ⟨h1, h2⟩ j
    split_ifs with hj
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · simpa [hlt] using h1 j
      · have hj' : j = ⟨r, hr⟩ := Fin.ext heq
        subst hj'
        exact h2
    · exact Set.mem_univ ω

private theorem prefixInter_eq_iInter {Ω : Type*} {m : ℕ} (E : Fin m → Set Ω) :
    prefixInter E m = ⋂ k : Fin m, E k := by
  ext ω
  simp only [prefixInter, Set.mem_iInter]
  refine forall_congr' fun j => ?_
  simp [j.isLt]

private theorem ennreal_prob_prefixInter_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω)
    (hE : ∀ k, MeasurableSet (E k)) (r : ℕ) (hr : r ≤ m) :
    P (prefixInter E r) =
      ∏ k : Fin m, if (k : ℕ) < r then ProbabilityTheory.cond P (prefixInter E k) (E k) else 1 := by
  induction r with
  | zero =>
    simp [prefixInter_zero, measure_univ]
  | succ r ih =>
    have hr_lt : r < m := hr
    let k0 : Fin m := ⟨r, hr_lt⟩
    rw [prefixInter_succ E r hr_lt,
      ← ProbabilityTheory.cond_mul_eq_inter (measurableSet_prefixInter E hE r) (E k0) P,
      ih (Nat.le_of_lt hr_lt)]
    have hL :
        (∏ k : Fin m, if (k : ℕ) < r + 1 then
          ProbabilityTheory.cond P (prefixInter E k) (E k) else 1) =
        ProbabilityTheory.cond P (prefixInter E k0) (E k0) *
          ∏ k ∈ Finset.univ.erase k0, if (k : ℕ) < r + 1 then
            ProbabilityTheory.cond P (prefixInter E k) (E k) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      simp [k0]
    have hR :
        (∏ k : Fin m, if (k : ℕ) < r then
          ProbabilityTheory.cond P (prefixInter E k) (E k) else 1) =
        1 * ∏ k ∈ Finset.univ.erase k0, if (k : ℕ) < r then
          ProbabilityTheory.cond P (prefixInter E k) (E k) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      simp [k0]
    rw [hL, hR, one_mul]
    refine (congrArg (ProbabilityTheory.cond P (prefixInter E k0) (E k0) * ·)
      (Finset.prod_congr rfl fun k hk => ?_)).symm
    have hkne : (k : ℕ) ≠ r := fun heq => (Finset.mem_erase.mp hk).1 (Fin.ext heq)
    have hiff : (k : ℕ) < r + 1 ↔ (k : ℕ) < r := by omega
    simp only [hiff]

/-- Chain rule for sequential conditional probabilities in `ℝ≥0∞`: on any probability space
`(Ω, P)`, the probability of `⋂ k, E k` equals the product of the conditional probabilities
`P[E k | ⋂ j < k, E j]`. -/
theorem ennreal_prob_inter_eq_prod_of_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω) (hE : ∀ k, MeasurableSet (E k)) :
    P (⋂ k : Fin m, E k) =
      ∏ k : Fin m,
        ProbabilityTheory.cond P (⋂ j : Fin m, if (j : ℕ) < k then E j else Set.univ) (E k) := by
  have h := ennreal_prob_prefixInter_eq_prod P E hE m le_rfl
  rw [prefixInter_eq_iInter] at h
  have hprod :
      (∏ k : Fin m, if (k : ℕ) < m then ProbabilityTheory.cond P (prefixInter E k) (E k) else 1) =
        ∏ k : Fin m, ProbabilityTheory.cond P (prefixInter E k) (E k) :=
    Finset.prod_congr rfl fun k _ => ite_eq_left_iff.mpr (fun hk => absurd k.isLt hk)
  simpa only [prefixInter] using h.trans hprod

/-- Chain rule for sequential conditional probabilities on any probability space `(Ω, P)`:
the probability `P.real (⋂ k, E k)` equals the product of the conditional event probabilities
`P[|⋂ j < k, E j].real (E k)`. -/
theorem prob_inter_eq_prod_of_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω) (hE : ∀ k, MeasurableSet (E k)) :
    P.real (⋂ k : Fin m, E k) =
      ∏ k : Fin m,
        (ProbabilityTheory.cond P (⋂ j : Fin m, if (j : ℕ) < k then E j else Set.univ)).real
          (E k) := by
  have h := congrArg ENNReal.toReal (ennreal_prob_inter_eq_prod_of_cond P E hE)
  simpa only [Measure.real, ENNReal.toReal_prod] using h

/-- Filtration `ℱ̃_k = σ{ E_j : j < k }` generated by the first `k` historical event indicators. -/
@[instance_reducible]
def uncertainHistoryFiltration {Ω : Type*} (E : ℕ → Set Ω) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {s : Set Ω | ∃ j < k, s = E j}

theorem uncertainHistoryFiltration_mono {Ω : Type*} (E : ℕ → Set Ω) :
    Monotone (uncertainHistoryFiltration E) := by
  intro a b hab
  refine MeasurableSpace.generateFrom_mono ?_
  rintro s ⟨j, hja, rfl⟩
  exact ⟨j, hja.trans_le hab, rfl⟩

theorem uncertainHistoryFiltration_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (E : ℕ → Set Ω)
    (hE : ∀ j, MeasurableSet (E j)) (k : ℕ) :
    uncertainHistoryFiltration E k ≤ mΩ := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨j, _, rfl⟩
  exact hE j

theorem measurableSet_uncertainHistoryFiltration {Ω : Type*} (E : ℕ → Set Ω) {j k : ℕ}
    (hjk : j < k) :
    MeasurableSet[uncertainHistoryFiltration E k] (E j) :=
  MeasurableSpace.measurableSet_generateFrom ⟨j, hjk, rfl⟩

/-- Filtration-based chain rule using conditional expectations `P[1_{E k} | ℱ k]`: if on the
history event `⋂ j < k, E j` the conditional expectation `P[1_{E k} | ℱ k]` equals `p k`
almost surely, then `P.real (⋂ k, E k) = ∏ k, p k`. -/
theorem prob_inter_eq_prod_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (ℱ : Fin m → MeasurableSpace Ω) (hℱ : ∀ k, ℱ k ≤ mΩ)
    (hEℱ : ∀ j k : Fin m, (j : ℕ) < k → MeasurableSet[ℱ k] (E j))
    (p : Fin m → ℝ)
    (hp : ∀ k : Fin m, ∀ᵐ ω ∂P,
      ω ∈ (⋂ j : Fin m, if (j : ℕ) < k then E j else Set.univ) →
        P[(E k).indicator (fun _x => (1 : ℝ)) | ℱ k] ω = p k) :
    P.real (⋂ k : Fin m, E k) = ∏ k : Fin m, p k := by
  have hprefix : ∀ r : ℕ, r ≤ m →
      P.real (prefixInter E r) = ∏ k : Fin m, if (k : ℕ) < r then p k else 1 := by
    intro r hr
    induction r with
    | zero =>
      simp [prefixInter_zero]
    | succ r ih =>
      have hr_lt : r < m := hr
      let k0 : Fin m := ⟨r, hr_lt⟩
      let B : Set Ω := prefixInter E r
      have hB_meas : MeasurableSet[ℱ k0] B := by
        refine MeasurableSet.iInter fun j => ?_
        split_ifs with hj
        · exact hEℱ j k0 hj
        · exact MeasurableSet.univ
      have hint_ind : Integrable ((E k0).indicator (fun _x => (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hE k0)
      have hset := MeasureTheory.setIntegral_condExp (hℱ k0) hint_ind hB_meas
      have hLHS :
          ∫ ω in B, P[(E k0).indicator (fun _x => (1 : ℝ)) | ℱ k0] ω ∂P =
            p k0 * P.real B := by
        have hcongr :
            ∫ ω in B, P[(E k0).indicator (fun _x => (1 : ℝ)) | ℱ k0] ω ∂P =
              ∫ _ω in B, p k0 ∂P :=
          MeasureTheory.setIntegral_congr_ae (hℱ k0 B hB_meas) (hp k0)
        rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      have hRHS :
          ∫ ω in B, (E k0).indicator (fun _x => (1 : ℝ)) ω ∂P =
            P.real (prefixInter E (r + 1)) := by
        rw [MeasureTheory.setIntegral_indicator (hE k0), MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_one, ← prefixInter_succ E r hr_lt]
      rw [← hRHS, ← hset, hLHS, ih (Nat.le_of_lt hr_lt)]
      have hL :
          (∏ k : Fin m, if (k : ℕ) < r + 1 then p k else 1) =
            p k0 * ∏ k ∈ Finset.univ.erase k0, if (k : ℕ) < r + 1 then p k else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        simp [k0]
      have hR :
          (∏ k : Fin m, if (k : ℕ) < r then p k else 1) =
            1 * ∏ k ∈ Finset.univ.erase k0, if (k : ℕ) < r then p k else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        simp [k0]
      rw [hL, hR, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkne : (k : ℕ) ≠ r := fun heq => (Finset.mem_erase.mp hk).1 (Fin.ext heq)
      have hiff : (k : ℕ) < r + 1 ↔ (k : ℕ) < r := by omega
      simp only [hiff]
  simpa only [prefixInter_eq_iInter, Fin.isLt, ↓reduceIte] using hprefix m le_rfl

/-! ### Continuous-time likelihood and log-likelihood identity -/

/-- Continuous-time likelihood `ℒ` of observing `n` events in uncertain windows `Δ_1, ..., Δ_n`
and no further event before horizon `T`, given conditional intensity `lam : ℝ → ℝ`. -/
noncomputable def contTimeLikelihood (w : UncertainEventWindows n T) (lam : ℝ → ℝ) : ℝ :=
  (∏ k : Fin n, windowEventProb (w.prevRight k) (w.left k) (w.right k) lam) *
    survivalFromHazard w.lastRight lam T

theorem contTimeLikelihood_def (w : UncertainEventWindows n T) (lam : ℝ → ℝ) :
    contTimeLikelihood w lam =
      (∏ k : Fin n, windowEventProb (w.prevRight k) (w.left k) (w.right k) lam) *
        survivalFromHazard w.lastRight lam T :=
  rfl

/-- Continuous-time log-likelihood `ℓ = log ℒ` for uncertain event windows. -/
noncomputable def contTimeLogLikelihood (w : UncertainEventWindows n T) (lam : ℝ → ℝ) : ℝ :=
  Real.log (contTimeLikelihood w lam)

theorem contTimeLogLikelihood_def (w : UncertainEventWindows n T) (lam : ℝ → ℝ) :
    contTimeLogLikelihood w lam = Real.log (contTimeLikelihood w lam) :=
  rfl

/-- Sequence of `n + 1` measurable events `{t_k ∈ Δ_k}` for `k < n` and `{t_n > T}` for `k = n`
associated with uncertain event windows `w` and event-time random variables `t`. -/
def uncertainWindowEvents {Ω : Type*} (w : UncertainEventWindows n T)
    (t : Fin (n + 1) → Ω → ℝ) : Fin (n + 1) → Set Ω :=
  Fin.snoc (fun k : Fin n => t k.castSucc ⁻¹' w.interval k) (t (Fin.last n) ⁻¹' Set.Ioi T)

theorem measurableSet_uncertainWindowEvents {Ω : Type*} [MeasurableSpace Ω]
    (w : UncertainEventWindows n T) (t : Fin (n + 1) → Ω → ℝ) (ht : ∀ k, Measurable (t k))
    (k : Fin (n + 1)) :
    MeasurableSet (uncertainWindowEvents w t k) := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [uncertainWindowEvents, Fin.snoc_last]
    exact ht (Fin.last n) measurableSet_Ioi
  · simp only [uncertainWindowEvents, Fin.snoc_castSucc]
    exact ht j.castSucc measurableSet_Ioc

theorem iInter_uncertainWindowEvents {Ω : Type*} (w : UncertainEventWindows n T)
    (t : Fin (n + 1) → Ω → ℝ) :
    (⋂ k : Fin (n + 1), uncertainWindowEvents w t k) =
      {ω | (∀ k : Fin n, t k.castSucc ω ∈ w.interval k) ∧ T < t (Fin.last n) ω} := by
  ext ω
  simp only [Set.mem_iInter, Fin.forall_fin_succ', uncertainWindowEvents, Fin.snoc_castSucc,
    Fin.snoc_last, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, and_comm]

/-- Expressing the joint probability `Pr[t_1 ∈ Δ_1, ..., t_n ∈ Δ_n, t_{n+1} > T]` as
`contTimeLikelihood w lam` when the sequential conditional event probabilities match
`windowEventProb` and `survivalFromHazard`. -/
theorem prob_uncertainWindowEvents_eq_contTimeLikelihood {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (w : UncertainEventWindows n T)
    (t : Fin (n + 1) → Ω → ℝ) (ht : ∀ k, Measurable (t k)) (lam : ℝ → ℝ)
    (hwin : ∀ k : Fin n,
      (ProbabilityTheory.cond P
        (⋂ j : Fin n, if (j : ℕ) < k then t j.castSucc ⁻¹' w.interval j else Set.univ)).real
        (t k.castSucc ⁻¹' w.interval k) =
      windowEventProb (w.prevRight k) (w.left k) (w.right k) lam)
    (hlast :
      (ProbabilityTheory.cond P (⋂ j : Fin n, t j.castSucc ⁻¹' w.interval j)).real
        (t (Fin.last n) ⁻¹' Set.Ioi T) =
      survivalFromHazard w.lastRight lam T) :
    P.real {ω | (∀ k : Fin n, t k.castSucc ω ∈ w.interval k) ∧ T < t (Fin.last n) ω} =
      contTimeLikelihood w lam := by
  rw [← iInter_uncertainWindowEvents w t,
    prob_inter_eq_prod_of_cond P (uncertainWindowEvents w t)
      (measurableSet_uncertainWindowEvents w t ht),
    Fin.prod_univ_castSucc, contTimeLikelihood]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hcond :
        (⋂ j : Fin (n + 1), if (j : ℕ) < (k.castSucc : ℕ) then
          uncertainWindowEvents w t j else Set.univ) =
        (⋂ j : Fin n, if (j : ℕ) < k then t j.castSucc ⁻¹' w.interval j else Set.univ) := by
      ext ω
      simp only [Set.mem_iInter, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]
      have hnot : ¬ (n < (k : ℕ)) := Nat.not_lt.mpr k.isLt.le
      simp only [hnot, ↓reduceIte, Set.mem_univ, and_true, uncertainWindowEvents,
        Fin.snoc_castSucc]
    rw [hcond]
    simp only [uncertainWindowEvents, Fin.snoc_castSucc]
    exact hwin k
  · have hcond :
        (⋂ j : Fin (n + 1), if (j : ℕ) < (Fin.last n : ℕ) then
          uncertainWindowEvents w t j else Set.univ) =
        (⋂ j : Fin n, t j.castSucc ⁻¹' w.interval j) := by
      ext ω
      simp only [Set.mem_iInter, Fin.forall_fin_succ', Fin.val_last, Fin.val_castSucc,
        Fin.isLt, ↓reduceIte, lt_irrefl, Set.mem_univ, and_true, uncertainWindowEvents,
        Fin.snoc_castSucc]
    rw [hcond]
    simp only [uncertainWindowEvents, Fin.snoc_last]
    exact hlast

private def prefixRightOrZero (w : UncertainEventWindows n T) (m : ℕ) (hm : m ≤ n) : ℝ :=
  if h : m = 0 then 0 else
    w.right ⟨m - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans_le hm⟩

private theorem prefixRightOrZero_nonneg (w : UncertainEventWindows n T) (m : ℕ) (hm : m ≤ n) :
    0 ≤ prefixRightOrZero w m hm := by
  by_cases h : m = 0
  · simp [prefixRightOrZero, h]
  · simp only [prefixRightOrZero, h, ↓reduceDIte]
    exact w.nonneg_right _

private theorem prefixRightOrZero_eq_lastRight (w : UncertainEventWindows n T) :
    prefixRightOrZero w n le_rfl = w.lastRight := by
  cases n with
  | zero => simp [prefixRightOrZero]
  | succ m => simp [prefixRightOrZero]

private theorem sum_prefix_window_integrals (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T) (m : ℕ) (hm : m ≤ n) :
    (∑ k : Fin m, ∫ s in w.prevRight ⟨k.val, lt_of_lt_of_le k.isLt hm⟩..
        w.right ⟨k.val, lt_of_lt_of_le k.isLt hm⟩, lam s) =
      ∫ s in (0 : ℝ)..prefixRightOrZero w m hm, lam s := by
  induction m with
  | zero =>
    simp [prefixRightOrZero]
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_lt hm
    rw [Fin.sum_univ_castSucc]
    change (∑ k : Fin m, ∫ s in w.prevRight ⟨k.val, lt_of_lt_of_le k.isLt hm_le⟩..
        w.right ⟨k.val, lt_of_lt_of_le k.isLt hm_le⟩, lam s) +
      ∫ s in w.prevRight ⟨m, hm⟩..w.right ⟨m, hm⟩, lam s =
      ∫ s in (0 : ℝ)..prefixRightOrZero w (m + 1) hm, lam s
    rw [ih hm_le]
    let km : Fin n := ⟨m, hm⟩
    have hprev : w.prevRight km = prefixRightOrZero w m hm_le := by
      cases m with
      | zero => simp [km, prefixRightOrZero, UncertainEventWindows.prevRight]
      | succ p => simp [km, prefixRightOrZero, UncertainEventWindows.prevRight]
    have h0a : 0 ≤ prefixRightOrZero w m hm_le := prefixRightOrZero_nonneg w m hm_le
    have hab : prefixRightOrZero w m hm_le ≤ w.right km := by
      rw [← hprev]
      exact (w.prevRight_lt_right km).le
    have hbT : w.right km ≤ T := w.right_le km
    have hI1 : IntervalIntegrable lam volume 0 (prefixRightOrZero w m hm_le) := by
      refine hlam.mono_set ?_
      rw [uIcc_of_le h0a, uIcc_of_le hT]
      exact Set.Icc_subset_Icc le_rfl (hab.trans hbT)
    have hI2 : IntervalIntegrable lam volume (prefixRightOrZero w m hm_le) (w.right km) := by
      refine hlam.mono_set ?_
      rw [uIcc_of_le hab, uIcc_of_le hT]
      exact Set.Icc_subset_Icc h0a hbT
    have hsub : prefixRightOrZero w (m + 1) hm = w.right km := by
      simp [prefixRightOrZero, km]
    rw [hsub, ← hprev]
    exact intervalIntegral.integral_add_adjacent_intervals hI1 hI2

/-- Product-exponential factorization of `contTimeLikelihood`: under `0 ≤ T` and interval
integrability of `lam` on `[0, T]`, the telescoping window integrals combine into `-∫ 0..T, lam`. -/
theorem contTimeLikelihood_eq_prod_mul_exp (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T) :
    contTimeLikelihood w lam =
      (∏ k : Fin n, (Real.exp (∫ s in w.left k..w.right k, lam s) - 1)) *
        Real.exp (-∫ s in (0 : ℝ)..T, lam s) := by
  have hwin : ∀ k : Fin n,
      windowEventProb (w.prevRight k) (w.left k) (w.right k) lam =
        Real.exp (-∫ s in w.prevRight k..w.right k, lam s) *
          (Real.exp (∫ s in w.left k..w.right k, lam s) - 1) := by
    intro k
    have hsub : [[w.prevRight k, w.right k]] ⊆ [[(0 : ℝ), T]] := by
      rw [uIcc_of_le (w.prevRight_lt_right k).le, uIcc_of_le hT]
      exact Set.Icc_subset_Icc (w.nonneg_prevRight k) (w.right_le k)
    exact windowEventProb_eq_exp_mul_sub_one (w.prevRight_le_left k) (w.left_lt_right k).le
      (hlam.mono_set hsub)
  rw [contTimeLikelihood, Finset.prod_congr rfl (fun k _ => hwin k), Finset.prod_mul_distrib,
    survivalFromHazard,
    mul_comm (∏ k : Fin n, Real.exp (-∫ s in w.prevRight k..w.right k, lam s)) _,
    mul_assoc, ← Real.exp_sum, ← Real.exp_add]
  congr 2
  have hsum_n := sum_prefix_window_integrals w lam hT hlam n le_rfl
  rw [prefixRightOrZero_eq_lastRight] at hsum_n
  have hsum_eq :
      (∑ k : Fin n, -∫ s in w.prevRight k..w.right k, lam s) =
        -∫ s in (0 : ℝ)..w.lastRight, lam s := by
    rw [Finset.sum_neg_distrib, ← hsum_n]
  have hI1 : IntervalIntegrable lam volume 0 w.lastRight := by
    refine hlam.mono_set ?_
    rw [uIcc_of_le w.nonneg_lastRight, uIcc_of_le hT]
    exact Set.Icc_subset_Icc le_rfl (w.lastRight_le hT)
  have hI2 : IntervalIntegrable lam volume w.lastRight T := by
    refine hlam.mono_set ?_
    rw [uIcc_of_le (w.lastRight_le hT), uIcc_of_le hT]
    exact Set.Icc_subset_Icc w.nonneg_lastRight le_rfl
  have htot := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  linarith [hsum_eq, htot]

/-- Strict positivity of `contTimeLikelihood w lam` when `0 ≤ T`, `lam` is interval integrable
on `[0, T]`, and each uncertainty window has strictly positive cumulative hazard. -/
theorem contTimeLikelihood_pos (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T)
    (hpos : ∀ k : Fin n, 0 < ∫ s in w.left k..w.right k, lam s) :
    0 < contTimeLikelihood w lam := by
  rw [contTimeLikelihood_eq_prod_mul_exp w lam hT hlam]
  refine mul_pos (Finset.prod_pos fun k _ => ?_) (Real.exp_pos _)
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos k))

/-- Continuous-time log-likelihood identity: for `0 ≤ T`, interval integrable `lam` on `[0, T]`,
and strictly positive window cumulative hazards `0 < ∫_{Δ_k^l}^{Δ_k^r} λ(s) ds`,
`log ℒ = ∑_{k=1}^n log (exp (∫_{Δ_k^l}^{Δ_k^r} λ(s) ds) - 1) - ∫_0^T λ(s) ds`. -/
theorem logLikelihood_timeOnly_eq (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T)
    (hpos : ∀ k : Fin n, 0 < ∫ s in w.left k..w.right k, lam s) :
    Real.log (contTimeLikelihood w lam) =
      (∑ k : Fin n, Real.log (Real.exp (∫ s in w.left k..w.right k, lam s) - 1)) -
        ∫ s in (0 : ℝ)..T, lam s := by
  rw [contTimeLikelihood_eq_prod_mul_exp w lam hT hlam]
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (∫ s in w.left k..w.right k, lam s) - 1 ≠ 0 :=
    fun k _ => (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos k))).ne'
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hne) (Real.exp_ne_zero _),
    Real.log_prod hne, Real.log_exp, sub_eq_add_neg]

theorem contTimeLogLikelihood_eq (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T)
    (hpos : ∀ k : Fin n, 0 < ∫ s in w.left k..w.right k, lam s) :
    contTimeLogLikelihood w lam =
      (∑ k : Fin n, Real.log (Real.exp (∫ s in w.left k..w.right k, lam s) - 1)) -
        ∫ s in (0 : ℝ)..T, lam s :=
  logLikelihood_timeOnly_eq w lam hT hlam hpos

/-- Corollary of `logLikelihood_timeOnly_eq` when `lam` is pointwise strictly positive on
`[0, T]`. -/
theorem logLikelihood_timeOnly_eq_of_pos (w : UncertainEventWindows n T) (lam : ℝ → ℝ)
    (hT : 0 ≤ T) (hlam : IntervalIntegrable lam volume 0 T)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < lam t) :
    Real.log (contTimeLikelihood w lam) =
      (∑ k : Fin n, Real.log (Real.exp (∫ s in w.left k..w.right k, lam s) - 1)) -
        ∫ s in (0 : ℝ)..T, lam s := by
  refine logLikelihood_timeOnly_eq w lam hT hlam fun k => ?_
  have hle : w.left k ≤ w.right k := (w.left_lt_right k).le
  have hsub : [[w.left k, w.right k]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le hle, uIcc_of_le hT]
    exact Set.Icc_subset_Icc (w.nonneg_left k) (w.right_le k)
  have hint_k : IntegrableOn lam (Set.Ioc (w.left k) (w.right k)) volume :=
    (hlam.mono_set hsub).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (w.left k) (w.right k))] lam := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    exact (hpos s ⟨(w.nonneg_left k).trans hs.1.le, hs.2.trans (w.right_le k)⟩).le
  rw [intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint_k]
  have hsupp : Set.Ioc (w.left k) (w.right k) ⊆ Function.support lam ∩
      Set.Ioc (w.left k) (w.right k) := by
    intro s hs
    exact ⟨(hpos s ⟨(w.nonneg_left k).trans hs.1.le, hs.2.trans (w.right_le k)⟩).ne', hs⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  rw [Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr (w.left_lt_right k)

/-! ### Influence kernel parameterization and shrinking-window limit -/

/-- Continuous-time conditional intensity `λ[k](t)` parameterized by baseline intensity `μ` and
influence kernel `k(t', t)` averaged over completed uncertainty windows `Δ_i = (left i, right i]`
satisfying `right i < t`. -/
noncomputable def contTimeKernelIntensity (μ : ℝ) (k : ℝ → ℝ → ℝ) (w : UncertainEventWindows n T)
    (t : ℝ) : ℝ :=
  μ + ∑ i : Fin n, if w.right i < t then
    (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' t else 0

theorem contTimeKernelIntensity_def (μ : ℝ) (k : ℝ → ℝ → ℝ) (w : UncertainEventWindows n T)
    (t : ℝ) :
    contTimeKernelIntensity μ k w t =
      μ + ∑ i : Fin n, if w.right i < t then
        (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' t else 0 :=
  rfl

/-- Stationary (time-invariant) influence kernel `k(t', t) = ψ(t - t')` depending only on the
time lag `t - t'`. -/
def stationaryKernel (ψ : ℝ → ℝ) (t' t : ℝ) : ℝ := ψ (t - t')

@[simp, grind =]
theorem stationaryKernel_apply (ψ : ℝ → ℝ) (t' t : ℝ) :
    stationaryKernel ψ t' t = ψ (t - t') :=
  rfl

/-- Specialization of `contTimeKernelIntensity` to a stationary kernel `k(t', t) = ψ(t - t')`. -/
theorem contTimeKernelIntensity_stationary (μ : ℝ) (ψ : ℝ → ℝ)
    (w : UncertainEventWindows n T) (t : ℝ) :
    contTimeKernelIntensity μ (stationaryKernel ψ) w t =
      μ + ∑ i : Fin n, if w.right i < t then
        (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, ψ (t - t') else 0 :=
  rfl

/-- Lag-variable form of `contTimeKernelIntensity` for a stationary kernel `ψ`. -/
theorem contTimeKernelIntensity_stationary_lag (μ : ℝ) (ψ : ℝ → ℝ)
    (w : UncertainEventWindows n T) (t : ℝ) :
    contTimeKernelIntensity μ (stationaryKernel ψ) w t =
      μ + ∑ i : Fin n, if w.right i < t then
        (1 / w.windowLength i) * ∫ τ in (t - w.right i)..(t - w.left i), ψ τ else 0 := by
  simp only [contTimeKernelIntensity_stationary, intervalIntegral.integral_comp_sub_left]

/-- Classical time-certain Hawkes conditional intensity `λ[k](t) = μ + ∑_{i, t_i < t} k(t_i, t)`
for exact event timestamps `eventTimes : Fin n → ℝ`. -/
noncomputable def classicalHawkesIntensity (μ : ℝ) (k : ℝ → ℝ → ℝ) (eventTimes : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  μ + ∑ i : Fin n, if eventTimes i < t then k (eventTimes i) t else 0

theorem classicalHawkesIntensity_def (μ : ℝ) (k : ℝ → ℝ → ℝ) (eventTimes : Fin n → ℝ)
    (t : ℝ) :
    classicalHawkesIntensity μ k eventTimes t =
      μ + ∑ i : Fin n, if eventTimes i < t then k (eventTimes i) t else 0 :=
  rfl

private theorem tendsto_windowAverage_of_shrink {ι : Type*} {F : Filter ι}
    (g : ℝ → ℝ) (t₀ : ℝ) (l r : ι → ℝ)
    (hlr : ∀ m, l m < r m)
    (hmem : ∀ m, t₀ ∈ Set.Ioc (l m) (r m))
    (hshrink : Filter.Tendsto (fun m => r m - l m) F (𝓝 0))
    (hint : ∀ m, IntervalIntegrable g volume (l m) (r m))
    (hcont : ContinuousAt g t₀) :
    Filter.Tendsto (fun m => (1 / (r m - l m)) * ∫ t' in l m..r m, g t') F (𝓝 (g t₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hlen : ∀ᶠ m in F, r m - l m < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hshrink δ hδ] with m hm
    have hpos : 0 < r m - l m := sub_pos.mpr (hlr m)
    simpa [Real.dist_eq, abs_of_pos hpos] using hm
  filter_upwards [hlen] with m hm
  have hpos : 0 < r m - l m := sub_pos.mpr (hlr m)
  have hne : r m - l m ≠ 0 := hpos.ne'
  have hsub :
      (1 / (r m - l m)) * (∫ t' in l m..r m, g t') - g t₀ =
        (1 / (r m - l m)) * ∫ t' in l m..r m, (g t' - g t₀) := by
    rw [intervalIntegral.integral_sub (hint m) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  have hbound : ∀ t' ∈ [[l m, r m]], ‖g t' - g t₀‖ ≤ ε / 2 := by
    intro t' ht'
    rw [uIcc_of_le (hlr m).le] at ht'
    have ht0 := hmem m
    have hdist : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht'.1, ht'.2, ht0.1, ht0.2]
    exact (hball hdist).le
  have hint_norm : ‖∫ t' in l m..r m, (g t' - g t₀)‖ ≤ (ε / 2) * |r m - l m| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t' ht' =>
      hbound t' (uIoc_subset_uIcc ht')
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub, norm_mul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hpos)]
  rw [abs_of_pos hpos] at hint_norm
  have hle : (1 / (r m - l m)) * ‖∫ t' in l m..r m, (g t' - g t₀)‖ ≤ ε / 2 := by
    calc (1 / (r m - l m)) * ‖∫ t' in l m..r m, (g t' - g t₀)‖
        ≤ (1 / (r m - l m)) * ((ε / 2) * (r m - l m)) :=
          mul_le_mul_of_nonneg_left hint_norm (one_div_pos.mpr hpos).le
      _ = ε / 2 := by field_simp
  exact hle.trans_lt (half_lt_self hε)

/-- Shrinking-window limit theorem: if `eventTimes i ∈ (left i, right i]` for each window
`w m` and the window lengths `windowLength i` converge to `0` along `F`, while `t' ↦ k t' t` is
interval integrable on each window and continuous at `eventTimes i`, then
`contTimeKernelIntensity μ k (w m) t → classicalHawkesIntensity μ k eventTimes t`. -/
theorem tendsto_contTimeKernelIntensity_of_shrink {ι : Type*} {F : Filter ι}
    (μ : ℝ) (k : ℝ → ℝ → ℝ)
    (w : ι → UncertainEventWindows n T) (eventTimes : Fin n → ℝ) (t : ℝ)
    (hmem : ∀ m i, eventTimes i ∈ Set.Ioc ((w m).left i) ((w m).right i))
    (hshrink : ∀ i, Filter.Tendsto (fun m => (w m).windowLength i) F (𝓝 0))
    (hint : ∀ m i, IntervalIntegrable (fun t' => k t' t) volume ((w m).left i) ((w m).right i))
    (hcont : ∀ i, ContinuousAt (fun t' => k t' t) (eventTimes i)) :
    Filter.Tendsto (fun m => contTimeKernelIntensity μ k (w m) t) F
      (𝓝 (classicalHawkesIntensity μ k eventTimes t)) := by
  simp only [contTimeKernelIntensity, classicalHawkesIntensity]
  refine Tendsto.const_add μ (tendsto_finsetSum Finset.univ fun i _ => ?_)
  rcases lt_trichotomy (eventTimes i) t with hlt | heq | hgt
  · have hright_tendsto : Filter.Tendsto (fun m => (w m).right i) F (𝓝 (eventTimes i)) := by
      have h0 : Filter.Tendsto (fun m => (w m).right i - eventTimes i) F (𝓝 0) := by
        refine squeeze_zero (fun m => sub_nonneg.mpr (hmem m i).2) (fun m => ?_) (hshrink i)
        rw [UncertainEventWindows.windowLength_def]
        linarith [(hmem m i).1]
      simpa using h0.add_const (eventTimes i)
    have hev_lt : ∀ᶠ m in F, (w m).right i < t :=
      hright_tendsto.eventually (Iio_mem_nhds hlt)
    have havg := tendsto_windowAverage_of_shrink (fun t' => k t' t) (eventTimes i)
      (fun m => (w m).left i) (fun m => (w m).right i)
      (fun m => (w m).left_lt_right i) (fun m => hmem m i) (hshrink i)
      (fun m => hint m i) (hcont i)
    simp only [hlt, ↓reduceIte]
    refine havg.congr' ?_
    filter_upwards [hev_lt] with m hm
    simp only [hm, ↓reduceIte, UncertainEventWindows.windowLength_def]
  · have hzero : ∀ m, (if (w m).right i < t then
        (1 / (w m).windowLength i) * ∫ t' in (w m).left i..(w m).right i, k t' t else 0) = 0 := by
      intro m
      have hnot : ¬((w m).right i < t) := not_lt.mpr (heq ▸ (hmem m i).2)
      simp only [hnot, ↓reduceIte]
    simp_rw [hzero]
    simp only [heq, lt_irrefl, ↓reduceIte]
    exact tendsto_const_nhds
  · have hzero : ∀ m, (if (w m).right i < t then
        (1 / (w m).windowLength i) * ∫ t' in (w m).left i..(w m).right i, k t' t else 0) = 0 := by
      intro m
      have hnot : ¬((w m).right i < t) := not_lt.mpr (hgt.le.trans (hmem m i).2)
      simp only [hnot, ↓reduceIte]
    simp_rw [hzero]
    simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact tendsto_const_nhds

/-- Corollary of `tendsto_contTimeKernelIntensity_of_shrink` when `t' ↦ k t' t` is continuous
on `ℝ`. -/
theorem tendsto_contTimeKernelIntensity_of_shrink_of_continuous {ι : Type*} {F : Filter ι}
    (μ : ℝ) (k : ℝ → ℝ → ℝ)
    (w : ι → UncertainEventWindows n T) (eventTimes : Fin n → ℝ) (t : ℝ)
    (hmem : ∀ m i, eventTimes i ∈ Set.Ioc ((w m).left i) ((w m).right i))
    (hshrink : ∀ i, Filter.Tendsto (fun m => (w m).windowLength i) F (𝓝 0))
    (hk : Continuous (fun t' => k t' t)) :
    Filter.Tendsto (fun m => contTimeKernelIntensity μ k (w m) t) F
      (𝓝 (classicalHawkesIntensity μ k eventTimes t)) :=
  tendsto_contTimeKernelIntensity_of_shrink μ k w eventTimes t hmem hshrink
    (fun _m _i => hk.intervalIntegrable _ _) (fun _i => hk.continuousAt)

/-! ### Non-vacuity witness -/

/-- Concrete two-window configuration `Δ_0 = (0, 1]` and `Δ_1 = (2, 3]` over `[0, 4]`. -/
def sampleEventWindows : UncertainEventWindows 2 4 where
  left := ![0, 2]
  right := ![1, 3]
  left_lt_right k := by fin_cases k <;> norm_num
  first_nonneg h := by norm_num
  nonoverlapping k hk := by
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  last_le h := by norm_num

/-- Non-vacuity witness verifying joint satisfiability of the continuous-time likelihood and
log-likelihood identity on `n = 2` windows `Δ_0 = (0, 1]`, `Δ_1 = (2, 3]` in `[0, 4]` with
baseline intensity `μ = 1` and positive continuous kernel `k(t', t) = exp (-(t - t'))`. -/
theorem exists_contTimeLogLikelihood_witness :
    ∃ (w : UncertainEventWindows 2 4) (μ : ℝ) (k : ℝ → ℝ → ℝ),
      0 < μ ∧ Continuous (Function.uncurry k) ∧ (∀ t' t, 0 < k t' t) ∧
      w.left 0 = 0 ∧ w.right 0 = 1 ∧ w.left 1 = 2 ∧ w.right 1 = 3 ∧
      0 < contTimeLikelihood w (contTimeKernelIntensity μ k w) ∧
      Real.log (contTimeLikelihood w (contTimeKernelIntensity μ k w)) =
        (∑ i : Fin 2,
          Real.log (Real.exp (∫ s in w.left i..w.right i,
            contTimeKernelIntensity μ k w s) - 1)) -
          ∫ s in (0 : ℝ)..4, contTimeKernelIntensity μ k w s := by
  let w : UncertainEventWindows 2 4 := sampleEventWindows
  let μ : ℝ := 1
  let k : ℝ → ℝ → ℝ := fun t' t => Real.exp (-(t - t'))
  let lam : ℝ → ℝ := contTimeKernelIntensity μ k w
  have hint_exp : ∀ i : Fin 2,
      IntervalIntegrable (fun t : ℝ =>
        (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' t) volume 0 4 := by
    intro i
    have hcont_i : Continuous (fun t : ℝ =>
        (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' t) := by
      have heq : (fun t : ℝ => (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' t) =
          fun t : ℝ =>
            ((1 / w.windowLength i) * ∫ t' in w.left i..w.right i, Real.exp t') *
              Real.exp (-t) := by
        ext t
        have hker : (fun t' : ℝ => k t' t) = fun t' : ℝ => Real.exp (-t) * Real.exp t' := by
          ext t'
          simp [k, ← Real.exp_add, sub_eq_add_neg, add_comm]
        rw [hker, intervalIntegral.integral_const_mul]
        ring
      rw [heq]
      exact Continuous.mul continuous_const (Real.continuous_exp.comp continuous_neg)
    exact hcont_i.intervalIntegrable 0 4
  have hlam_int : IntervalIntegrable lam volume 0 4 := by
    have hsum : IntervalIntegrable
        (fun t : ℝ => ∑ i : Fin 2, Set.indicator (Set.Ioi (w.right i))
          (fun s : ℝ => (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' s) t)
        volume 0 4 :=
      intervalIntegrable_finsetSum Finset.univ
        fun i _ => intervalIntegrable_indicator (hint_exp i) measurableSet_Ioi
    have hlam_eq : lam = fun t : ℝ => 1 + ∑ i : Fin 2, Set.indicator (Set.Ioi (w.right i))
        (fun s : ℝ => (1 / w.windowLength i) * ∫ t' in w.left i..w.right i, k t' s) t := by
      ext t
      simp [lam, μ, contTimeKernelIntensity, Set.indicator_apply]
    rw [hlam_eq]
    exact intervalIntegrable_const.add hsum
  have hlam_pos : ∀ i : Fin 2, 0 < ∫ s in w.left i..w.right i, lam s := by
    intro i
    have hge1 : ∀ t : ℝ, 1 ≤ lam t := by
      intro t
      have hsum_nn : 0 ≤ ∑ j : Fin 2, if w.right j < t then
          (1 / w.windowLength j) * ∫ t' in w.left j..w.right j, k t' t else 0 := by
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · refine mul_nonneg (one_div_pos.mpr (w.windowLength_pos j)).le ?_
          exact intervalIntegral.integral_nonneg (w.left_lt_right j).le
            (fun _t' _ht' => (Real.exp_pos _).le)
        · exact le_rfl
      have hdef : lam t = 1 + ∑ j : Fin 2, if w.right j < t then
          (1 / w.windowLength j) * ∫ t' in w.left j..w.right j, k t' t else 0 := rfl
      linarith [hdef, hsum_nn]
    have hsub : [[w.left i, w.right i]] ⊆ [[(0 : ℝ), 4]] := by
      rw [uIcc_of_le (w.left_lt_right i).le, uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (w.nonneg_left i) (w.right_le i)
    have hmono := intervalIntegral.integral_mono_on (w.left_lt_right i).le
      intervalIntegrable_const (hlam_int.mono_set hsub) (fun t _ => hge1 t)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    exact (w.windowLength_pos i).trans_le hmono
  refine ⟨w, μ, k, one_pos, ?_, fun _t' _t => Real.exp_pos _, ?_, ?_, ?_, ?_,
    contTimeLikelihood_pos w lam (by norm_num) hlam_int hlam_pos,
    logLikelihood_timeOnly_eq w lam (by norm_num) hlam_int hlam_pos⟩
  · change Continuous (fun p : ℝ × ℝ => Real.exp (-(p.2 - p.1)))
    exact Real.continuous_exp.comp (continuous_snd.sub continuous_fst).neg
  · simp [w, sampleEventWindows]
  · simp [w, sampleEventWindows]
  · simp [w, sampleEventWindows]
  · simp [w, sampleEventWindows]

end Papers.arxiv_2411_02694
