module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16947.UpperBoundSBal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `StochasticBalance` and Primal-Dual Analysis: Lemmas 8–10 (`arXiv:2411.16947`, §3 & App. A)

This module formalizes Algorithm 1 (`StochasticBalance`) in full generality (arbitrary vertex
weights `w_s ≥ 0`, variable server capacities `b_s`, and arbitrary edge probabilities
`p_{s, r} ∈ [0, 1]`), the primal-dual variable construction (`xHat`, `yHat`, `xBar`, `yBar`), and
Lemmas 8–10 of Susanne Albers and Sebastian Schubert, *Online $b$-Matching with Stochastic Rewards*
(`arXiv:2411.16947`):

* `balanceF`, `compConst`: the penalty function $f_s(x) = e^{x / b_s - 1}$ for $x \le b_s$ and $1$
  for $x > b_s$, and the target competitive constant $c = 1 - e^{-1}$.
* `stochasticBalance`: Algorithm 1 (extended to variable capacities and vertex weights per
  Appendix A.1–A.2).
* Primal-dual variable construction (`mHat`, `xHat`, `yHat`, `xBar`, `yBar`) and exact expectation
  identity `expectedReward_stochasticBalance_eq_dualObj`.
* **Lemma 8 (`lem:x(s)Integral`)**: `riemann_sum_ge_integral`, `lemma_xHat_integral` (general
  weighted/variable-$b_s$), and `lemma_xHat_integral_unweighted` (Section 3 specialization).
* **Lemma 9 (`lem:IdenticalExecutions`)**: `lemma_identical_executions`.
* **Lemma 10 (`lem:AssignmentsOfS`)**: `assignedList`, `stopIndex`, and `lemma_assignments_of_s`.
-/

open scoped ENNReal BigOperators Topology
open MeasureTheory intervalIntegral

public section

namespace Papers.arxiv_2411_16947

open Cslib.Algorithms.Lean.OnlineMatching.AdWords
open BMatchingInstance

/-! ### Penalty function `balanceF`, constant `compConst`, and Algorithm 1 (`stochasticBalance`) -/

/-- Target competitive ratio constant `c = 1 - 1 / e` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def compConst : ℝ := 1 - Real.exp (-1)

/-- The asymptotic constant `compConst = 1 - 1 / e` is strictly positive. -/
theorem compConst_pos : 0 < compConst := by
  unfold compConst
  have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Penalty function `f_b(x) = exp(x / b - 1)` for `x ≤ b` and `1` for `x > b`
(`arXiv:2411.16947`, §3 & App. A.1). -/
@[expose] noncomputable def balanceF (b : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (b : ℝ) then Real.exp (x / (b : ℝ) - 1) else 1

theorem balanceF_of_le {b : ℕ} {x : ℝ} (h : x ≤ (b : ℝ)) :
    balanceF b x = Real.exp (x / (b : ℝ) - 1) := by simp [balanceF, h]

/-- `balanceF b x` is nonnegative for all `b, x`. -/
theorem balanceF_nonneg (b : ℕ) (x : ℝ) : 0 ≤ balanceF b x := by
  unfold balanceF
  split_ifs
  · exact (Real.exp_pos _).le
  · norm_num

/-- `balanceF b x ≤ 1` for all `b ≥ 1` and all `x : ℝ`. -/
theorem balanceF_le_one {b : ℕ} (hb : 1 ≤ b) (x : ℝ) : balanceF b x ≤ 1 := by
  unfold balanceF
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hdiv : x / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr h
    linarith
  · exact le_rfl

/-- `balanceF b` is monotone non-decreasing on `ℝ` for every `b ≥ 1`. -/
theorem monotone_balanceF {b : ℕ} (hb : 1 ≤ b) : Monotone (balanceF b) := by
  intro x y hxy
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  unfold balanceF
  by_cases hx : x ≤ (b : ℝ) <;> by_cases hy : y ≤ (b : ℝ)
  · simp only [hx, hy, ↓reduceIte]
    exact Real.exp_le_exp.mpr (by linarith [div_le_div_of_nonneg_right hxy hb_pos.le])
  · simp only [hx, hy, ↓reduceIte]
    rw [Real.exp_le_one_iff]
    have : x / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hx
    linarith
  · exfalso; linarith
  · simp only [hx, hy, ↓reduceIte, le_rfl]

/-- `balanceF b` is continuous on `ℝ` for every `b ≥ 1`. -/
theorem continuous_balanceF {b : ℕ} (hb : 1 ≤ b) : Continuous (balanceF b) := by
  have hEq : balanceF b = fun x ↦ min (Real.exp (x / (b : ℝ) - 1)) 1 := by
    ext x
    unfold balanceF
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    by_cases hx : x ≤ (b : ℝ)
    · simp only [hx, ↓reduceIte]
      have hle : Real.exp (x / (b : ℝ) - 1) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : x / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hx
        linarith
      exact (min_eq_left hle).symm
    · simp only [hx, ↓reduceIte]
      have hge : 1 ≤ Real.exp (x / (b : ℝ) - 1) := by
        rw [Real.one_le_exp_iff]
        have : 1 ≤ x / (b : ℝ) := (one_le_div hb_pos).mpr (le_of_not_ge hx)
        linarith
      exact (min_eq_right hge).symm
  rw [hEq]
  exact (Real.continuous_exp.comp ((continuous_id.div_const (b : ℝ)).sub continuous_const)).min
    continuous_const

/-- Exact antiderivative of `balanceF b` on any interval `[a, c]` with `c ≤ b` (`b ≥ 1`). -/
theorem integral_balanceF_of_le {b : ℕ} (hb : 1 ≤ b) {a c : ℝ} (hac : a ≤ c) (hcb : c ≤ (b : ℝ)) :
    ∫ x in a..c, balanceF b x =
      (b : ℝ) * (Real.exp (c / (b : ℝ) - 1) - Real.exp (a / (b : ℝ) - 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcongr : ∫ x in a..c, balanceF b x = ∫ x in a..c, Real.exp (x / (b : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hac] at hx
    have hxb : x ≤ (b : ℝ) := le_trans hx.2 hcb
    simp [balanceF, hxb]
  rw [hcongr]
  let F : ℝ → ℝ := fun x ↦ (b : ℝ) * Real.exp (x / (b : ℝ) - 1)
  have hderiv : ∀ x ∈ Set.uIcc a c, HasDerivAt F (Real.exp (x / (b : ℝ) - 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / (b : ℝ) - 1) ((1 : ℝ) / (b : ℝ)) x := by
      simpa using ((hasDerivAt_id x).div_const (b : ℝ)).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t / (b : ℝ) - 1))
        (Real.exp (x / (b : ℝ) - 1) * (1 / (b : ℝ))) x := h1.exp
    have h3 : HasDerivAt F ((b : ℝ) * (Real.exp (x / (b : ℝ) - 1) * (1 / (b : ℝ)))) x :=
      h2.const_mul (b : ℝ)
    have hsimp : (b : ℝ) * (Real.exp (x / (b : ℝ) - 1) * (1 / (b : ℝ))) =
        Real.exp (x / (b : ℝ) - 1) := by
      field_simp [hb_pos.ne']
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun x ↦ Real.exp (x / (b : ℝ) - 1)) volume a c :=
    (Real.continuous_exp.comp
      ((continuous_id.div_const (b : ℝ)).sub continuous_const)).intervalIntegrable a c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- **Algorithm 1 (`StochasticBalance`)** (`arXiv:2411.16947`, §3 & App. A.1–A.2):
assigns each arriving request `r` to an eligible neighbor `s` with remaining capacity maximizing
`w_s * p_{s, r} * (1 - f_{b_s}(l_s))`, breaking ties by `[LinearOrder S]`. -/
@[expose] noncomputable def stochasticBalance {S : Type*} [LinearOrder S] :
    DetOnlineAlg S where
  choose cap weight hist curN curP :=
    let avail := curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s
    argmaxOver avail fun s ↦
      weight s * curP s * (1 - balanceF (cap s) (loadOfEnrichedHist hist s))

/-! ### Realization-level primal and dual variables (`mHat`, `xHat`, `yHat`, `xBar`, `yBar`) -/

/-- Load of server `s` strictly before request `r` arrives under `stochasticBalance` on `(G, Z)`. -/
@[expose] noncomputable def loadBefore {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) (r : Fin T) : ℝ :=
  ∑ r' ∈ Finset.univ.filter (fun r' : Fin T ↦ r'.1 < r.1),
    if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r' = some s then
      G.prob s r'
    else 0

/-- Total load of server `s` after all `T` requests under `stochasticBalance` on `(G, Z)`. -/
@[expose] noncomputable def loadAfter {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) : ℝ :=
  ∑ r : Fin T,
    if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s then
      G.prob s r
    else 0

theorem loadBefore_eq_zero_of_val_eq_zero {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) {r : Fin T} (hr : r.1 = 0) :
    loadBefore G Z s r = 0 := by
  simp [loadBefore, hr]

theorem loadBefore_le_loadAfter {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) (r : Fin T) :
    loadBefore G Z s r ≤ loadAfter G Z s := by
  unfold loadBefore loadAfter
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r' _ _ ↦ ?_
  split_ifs
  · exact (G.prob_mem_Icc s r').1
  · exact le_rfl

/-- `loadOfEnrichedHist` after `t` steps equals the sum of assigned edge probabilities `< t`. -/
theorem loadOfEnrichedHist_runHistoryUpTo {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (t : ℕ) (ht : t ≤ T) (s : S) :
    loadOfEnrichedHist (DetOnlineAlg.enrichHist G (A.runHistoryUpTo G Z t ht)) s =
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin T ↦ r'.1 < t),
        if A.assignmentAt G Z r' = some s then G.prob s r' else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    set hist := A.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)
    have hlen : hist.length = t := A.length_runHistoryUpTo G Z t (Nat.le_of_succ_le ht)
    let r : Fin T := ⟨t, ht⟩
    let c := A.assignmentAt G Z r
    let ok : Bool := match c with | some u => Z (u, r) | none => false
    have hstep : A.runHistoryUpTo G Z (t + 1) ht = hist ++ [(c, ok)] := rfl
    have hen : DetOnlineAlg.enrichHist G (hist ++ [(c, ok)]) =
        DetOnlineAlg.enrichHist G hist ++ [(G.neighbors r, fun u ↦ G.prob u r, (c, ok))] := by
      have h1 := DetOnlineAlg.enrichHist_append_singleton G hist (by omega) (c, ok)
      simpa only [Fin.mk.injEq, hlen, r] using h1
    have hfilter : Finset.univ.filter (fun r' : Fin T ↦ r'.1 < t + 1) =
        insert r (Finset.univ.filter (fun r' : Fin T ↦ r'.1 < t)) := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [r]
      omega
    have hr_not : r ∉ Finset.univ.filter (fun r' : Fin T ↦ r'.1 < t) := by
      simp [r]
    rw [hstep, hen, loadOfEnrichedHist_append, loadOfEnrichedHist_singleton, hprev, hfilter,
      Finset.sum_insert hr_not, add_comm]

/-- `loadBefore G Z s r` matches `loadOfEnrichedHist` on the prefix history before request `r`. -/
theorem loadOfEnrichedHist_eq_loadBefore {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) (r : Fin T) :
    loadOfEnrichedHist (DetOnlineAlg.enrichHist G
      (((stochasticBalance (S := S)).toOffline G).runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2))) s =
      loadBefore G Z s r :=
  loadOfEnrichedHist_runHistoryUpTo ((stochasticBalance (S := S)).toOffline G) G Z r.1
    (Nat.le_of_lt r.2) s

/-- Realization-level primal indicator `m̂(s, r)` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def mHat {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) (r : Fin T) : ℝ :=
  if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s then 1 else 0

/-- Realization-level dual server variable `x̂(s)` (`arXiv:2411.16947`, §3 & App. A.1–A.2). -/
@[expose] noncomputable def xHat {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) : ℝ :=
  ∑ r : Fin T,
    if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s then
      G.weight s * G.prob s r * balanceF (G.cap s) (loadBefore G Z s r) /
        ((G.cap s : ℝ) * compConst)
    else 0

/-- Realization-level dual request variable `ŷ(r)` (`arXiv:2411.16947`, §3 & App. A.1–A.2). -/
@[expose] noncomputable def yHat {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (r : Fin T) : ℝ :=
  match ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r with
  | some s =>
      G.weight s * G.prob s r * (1 - balanceF (G.cap s) (loadBefore G Z s r)) / compConst
  | none => 0

theorem xHat_eq_sum {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    xHat G Z s = ∑ r : Fin T,
      if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s then
        G.weight s * G.prob s r * balanceF (G.cap s) (loadBefore G Z s r) /
          ((G.cap s : ℝ) * compConst)
      else 0 := rfl

theorem yHat_of_assignmentAt_some {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (r : Fin T) {s : S}
    (h : ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s) :
    yHat G Z r =
      G.weight s * G.prob s r * (1 - balanceF (G.cap s) (loadBefore G Z s r)) / compConst := by
  simp [yHat, h]

/-- Expected primal variable `m(s, r) = E[m̂(s, r)]` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def mBar {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (r : Fin T) : ℝ :=
  pmfExpect G.edgePMF fun Z ↦ mHat G Z s r

/-- Expected dual server variable `x(s) = E[x̂(s)]` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def xBar {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) : ℝ :=
  pmfExpect G.edgePMF fun Z ↦ xHat G Z s

/-- Expected dual request variable `y(r) = E[ŷ(r)]` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def yBar {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (r : Fin T) : ℝ :=
  pmfExpect G.edgePMF fun Z ↦ yHat G Z r

/-- Pointwise nonnegativity of `x̂(s)`. -/
theorem xHat_nonneg {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    0 ≤ xHat G Z s := by
  unfold xHat
  refine Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · have hw := G.weight_nonneg s
    have hp := (G.prob_mem_Icc s r).1
    have hf := balanceF_nonneg (G.cap s) (loadBefore G Z s r)
    have hc := compConst_pos.le
    positivity
  · exact le_rfl

/-- Pointwise nonnegativity of `ŷ(r)` whenever all server capacities are at least `1`. -/
theorem yHat_nonneg {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, 1 ≤ G.cap s)
    (Z : S × Fin T → Bool) (r : Fin T) :
    0 ≤ yHat G Z r := by
  unfold yHat
  cases ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r with
  | none => exact le_rfl
  | some s =>
    have hw := G.weight_nonneg s
    have hp := (G.prob_mem_Icc s r).1
    have hf : 0 ≤ 1 - balanceF (G.cap s) (loadBefore G Z s r) :=
      sub_nonneg.mpr (balanceF_le_one (hcap s) _)
    have hc := compConst_pos.le
    positivity

/-- Nonnegativity of `xBar G s`. -/
theorem xBar_nonneg {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) :
    0 ≤ xBar G s :=
  pmfExpect_nonneg G.edgePMF fun Z ↦ xHat_nonneg G Z s

/-- Nonnegativity of `yBar G r`. -/
theorem yBar_nonneg {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, 1 ≤ G.cap s) (r : Fin T) :
    0 ≤ yBar G r :=
  pmfExpect_nonneg G.edgePMF fun Z ↦ yHat_nonneg G hcap Z r

/-- Pointwise primal-dual conservation `ΔD = ΔP / c` (`arXiv:2411.16947`, §3 & App. A.2):
`c * (∑_s b_s x̂(s) + ∑_r ŷ(r)) = ∑_s ∑_r w_s p_{s, r} m̂(s, r)`. -/
theorem primal_dual_pointwise {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, 1 ≤ G.cap s) (Z : S × Fin T → Bool) :
    compConst * (∑ s : S, (G.cap s : ℝ) * xHat G Z s + ∑ r : Fin T, yHat G Z r) =
      ∑ s : S, G.weight s * ∑ r : Fin T, G.prob s r * mHat G Z s r := by
  have hc_ne : compConst ≠ 0 := compConst_pos.ne'
  have h1 : ∑ s : S, (G.cap s : ℝ) * xHat G Z s =
      ∑ r : Fin T, ∑ s : S,
        if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s then
          G.weight s * G.prob s r * balanceF (G.cap s) (loadBefore G Z s r) / compConst
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold xHat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · have hb_ne : (G.cap s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hcap s; omega)
      field_simp [hb_ne, hc_ne]
    · simp
  have h2 : ∑ s : S, G.weight s * ∑ r : Fin T, G.prob s r * mHat G Z s r =
      ∑ r : Fin T, match ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r with
        | some s => G.weight s * G.prob s r
        | none => 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases ha : ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r with
    | none =>
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [mHat, ha]
    | some s₀ =>
      rw [Finset.sum_eq_single s₀]
      · simp [mHat, ha]
      · intro s _ hne
        simp [mHat, ha, Ne.symm hne]
      · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold yHat
  cases ha : ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r with
  | none =>
    simp
  | some s₀ =>
    rw [Finset.sum_eq_single s₀]
    · simp only [↓reduceIte]
      field_simp [hc_ne]
      ring
    · intro s _ hne
      simp [Ne.symm hne]
    · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀

/-- **Primal-dual expectation identity (`arXiv:2411.16947`, §3 & App. A.2)**:
`E[StochasticBalance(G)] = (1 - 1/e) * dualObj G (xBar G) (yBar G)`. -/
theorem expectedReward_stochasticBalance_eq_dualObj {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, 1 ≤ G.cap s) :
    (stochasticBalance (S := S)).expectedReward G = compConst * dualObj G (xBar G) (yBar G) := by
  rw [DetOnlineAlg.expectedReward_eq_toOffline,
    ((stochasticBalance (S := S)).toOffline G).expectedReward_eq_sum_assignProb G]
  unfold dualObj xBar yBar
  have hL : ∑ r : Fin T, ∑ s : S, G.weight s * G.prob s r *
        pmfExpect G.edgePMF (fun Z ↦
          if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s
          then (1 : ℝ) else 0) =
      pmfExpect G.edgePMF fun Z ↦
        ∑ s : S, G.weight s * ∑ r : Fin T, G.prob s r * mHat G Z s r := by
    have h1 (r : Fin T) : ∑ s : S, G.weight s * G.prob s r *
          pmfExpect G.edgePMF (fun Z ↦
            if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s
            then (1 : ℝ) else 0) =
        pmfExpect G.edgePMF fun Z ↦
          ∑ s : S, G.weight s * G.prob s r * mHat G Z s r := by
      have h2 (s : S) : G.weight s * G.prob s r *
            pmfExpect G.edgePMF (fun Z ↦
              if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s
              then (1 : ℝ) else 0) =
          pmfExpect G.edgePMF fun Z ↦ G.weight s * G.prob s r * mHat G Z s r := by
        rw [← pmfExpect_const_mul G.edgePMF]
        rfl
      simp_rw [h2]
      exact (pmfExpect_sum G.edgePMF _ _).symm
    simp_rw [h1]
    rw [← pmfExpect_sum G.edgePMF]
    refine pmfExpect_congr fun Z ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hR : compConst * (∑ s : S, (G.cap s : ℝ) * pmfExpect G.edgePMF (fun Z ↦ xHat G Z s) +
        ∑ r : Fin T, pmfExpect G.edgePMF (fun Z ↦ yHat G Z r)) =
      pmfExpect G.edgePMF fun Z ↦
        compConst * (∑ s : S, (G.cap s : ℝ) * xHat G Z s + ∑ r : Fin T, yHat G Z r) := by
    simp_rw [← pmfExpect_const_mul G.edgePMF, ← pmfExpect_sum G.edgePMF,
      ← pmfExpect_add G.edgePMF, ← pmfExpect_const_mul G.edgePMF]
  rw [hL, hR]
  exact pmfExpect_congr fun Z ↦ (primal_dual_pointwise G hcap Z).symm

/-! ### Lemma 8 (`lem:x(s)Integral`): Riemann-sum integral lower bound -/

/-- Left-shifted Riemann-sum integral inequality (`arXiv:2411.16947`, Lemma 8):
for any capacity `b ≥ 1` and any finite list of edge probabilities `ps` in `[0, 1]` summing to
`L = ps.sum`,
`∫ x in (-1)..(L - 1), balanceF b x ≤ ∑ i, balanceF b ((ps.take i).sum) * ps[i]`
and `∑ i, balanceF b ((ps.take i).sum) * ps[i] ≤ ∫ x in 0..L, balanceF b x`. -/
theorem riemann_sum_ge_integral {b : ℕ} (hb : 1 ≤ b) (ps : List ℝ)
    (hps : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..(ps.sum - 1), balanceF b x) ≤
      ∑ i : Fin ps.length, balanceF b ((ps.take i.1).sum) * ps[i.1] ∧
    (∑ i : Fin ps.length, balanceF b ((ps.take i.1).sum) * ps[i.1]) ≤
      ∫ x in (0 : ℝ)..ps.sum, balanceF b x := by
  induction ps using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton l p ih =>
    have hl : ∀ q ∈ l, q ∈ Set.Icc (0 : ℝ) 1 := fun q hq ↦ hps q (List.mem_append_left [p] hq)
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := hps p (List.mem_append_right l (List.mem_singleton_self p))
    obtain ⟨ih_lo, ih_hi⟩ := ih hl
    have hsum_eq : (l ++ [p]).sum = l.sum + p := by simp
    have hlen : (l ++ [p]).length = l.length + 1 := by simp
    have hsum_fin :
        ∑ i : Fin (l ++ [p]).length,
          balanceF b (((l ++ [p]).take i.1).sum) * (l ++ [p])[i.1] =
        (∑ i : Fin l.length, balanceF b ((l.take i.1).sum) * l[i.1]) +
          balanceF b l.sum * p := by
      let e : Fin (l.length + 1) ≃ Fin (l ++ [p]).length := finCongr hlen.symm
      rw [← Fintype.sum_equiv e (fun i ↦ balanceF b (((l ++ [p]).take i.1).sum) *
          (l ++ [p])[i.1]'(by omega))
        (fun j ↦ balanceF b (((l ++ [p]).take j.1).sum) * (l ++ [p])[j.1]) (fun i ↦ rfl)]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htake : (l ++ [p]).take i.1 = l.take i.1 := List.take_append_of_le_length (by omega)
        have hget : (l ++ [p])[i.1]'(by simp) = l[i.1] :=
          List.getElem_append_left i.2
        simp only [Fin.val_castSucc, htake, hget]
      · have htake : (l ++ [p]).take l.length = l := by
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        have hget : (l ++ [p])[l.length]'(by simp) = p := by simp
        simp only [Fin.val_last, htake, hget]
    rw [hsum_eq, hsum_fin]
    have hcont := continuous_balanceF hb
    have hmono := monotone_balanceF hb
    have hlo_step : ∫ x in (l.sum - 1)..(l.sum + p - 1), balanceF b x ≤
        balanceF b l.sum * p := by
      have hle : l.sum - 1 ≤ l.sum + p - 1 := by linarith [hp.1]
      have hbound : ∫ x in (l.sum - 1)..(l.sum + p - 1), balanceF b x ≤
          ∫ _x in (l.sum - 1)..(l.sum + p - 1), balanceF b l.sum := by
        refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun x hx ↦ ?_
        exact hmono (by linarith [hx.2, hp.2])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      linarith
    have hhi_step : balanceF b l.sum * p ≤ ∫ x in l.sum..(l.sum + p), balanceF b x := by
      have hle : l.sum ≤ l.sum + p := by linarith [hp.1]
      have hbound : ∫ _x in l.sum..(l.sum + p), balanceF b l.sum ≤
          ∫ x in l.sum..(l.sum + p), balanceF b x := by
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun x hx ↦ ?_
        exact hmono hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      linarith
    constructor
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) (l.sum - 1))
        (hcont.intervalIntegrable (l.sum - 1) (l.sum + p - 1))]
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 l.sum)
        (hcont.intervalIntegrable l.sum (l.sum + p))]
      linarith

/-- List of requests assigned to server `s` under `stochasticBalance` on `(G, Z)`, in order. -/
@[expose] noncomputable def assignedReqs {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) : List (Fin T) :=
  (List.finRange T).filter fun r ↦
    decide (((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s)

theorem assignedReqs_eq_filter {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    assignedReqs G Z s = (List.finRange T).filter fun r ↦
      decide (((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s) := rfl

/-- `loadAfter G Z s` equals the sum of `G.prob s r` over `r ∈ assignedReqs G Z s`. -/
theorem loadAfter_eq_assignedReqs_sum {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    loadAfter G Z s = ((assignedReqs G Z s).map fun r ↦ G.prob s r).sum := by
  have haux : ∀ (l : List (Fin T)), l.Nodup →
      (∑ r ∈ l.toFinset,
        if ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s
        then G.prob s r else 0) =
      ((l.filter fun r ↦
        decide (((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s)).map
          fun r ↦ G.prob s r).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons r tl ih =>
      rw [List.nodup_cons] at hl
      have hr_not : r ∉ tl.toFinset := by simpa using hl.1
      rw [List.toFinset_cons, Finset.sum_insert hr_not, ih hl.2, List.filter_cons]
      by_cases ha : ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s
      · simp [ha]
      · simp [ha]
  have huniv : (List.finRange T).toFinset = Finset.univ := by
    ext r; simp
  have := haux (List.finRange T) (List.nodup_finRange T)
  rwa [huniv] at this

/-- Prefix sum of probabilities along `assignedReqs` equals `loadBefore` at the `i`-th request. -/
theorem assignedReqs_prefix_eq_loadBefore {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S)
    (i : Fin (assignedReqs G Z s).length) :
    (((assignedReqs G Z s).map fun r ↦ G.prob s r).take i.1).sum =
      loadBefore G Z s ((assignedReqs G Z s)[i.1]) := by
  let R := assignedReqs G Z s
  let r₀ := R[i.1]
  have hsorted : R.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange T).filter _
  have hnodup : R.Nodup := (List.nodup_finRange T).filter _
  have htake_eq : (R.take i.1).toFinset =
      Finset.univ.filter fun r : Fin T ↦
        r.1 < r₀.1 ∧ ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s := by
    ext r
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨j, hj, hget⟩
      have hj_lt : j < i.1 := by
        rw [List.length_take] at hj; omega
      have hgetR : R[j]'(lt_trans hj_lt i.2) = r := by
        simpa [List.getElem_take] using hget
      have hmemR : r ∈ R := by
        rw [← hgetR]; exact List.getElem_mem _
      have ha : ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s := by
        have := (List.mem_filter.mp hmemR).2
        simpa using this
      have hlt : R[j]'(lt_trans hj_lt i.2) < R[i.1]'i.2 :=
        List.pairwise_iff_getElem.mp hsorted j i.1 (lt_trans hj_lt i.2) i.2 hj_lt
      rw [hgetR] at hlt
      exact ⟨hlt, ha⟩
    · rintro ⟨hlt, ha⟩
      have hmemR : r ∈ R :=
        List.mem_filter.mpr ⟨List.mem_finRange r, by simp [ha]⟩
      rw [List.mem_iff_getElem] at hmemR
      rcases hmemR with ⟨j, hj, rfl⟩
      have hj_lt : j < i.1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact lt_irrefl _ hlt
        · have hgt' : R[i.1]'i.2 < R[j]'hj :=
            List.pairwise_iff_getElem.mp hsorted i.1 j i.2 hj hgt
          exact lt_asymm hlt hgt'
      rw [List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
  have htake_nodup : (R.take i.1).Nodup := hnodup.take
  have hsum_list : ((R.map fun r ↦ G.prob s r).take i.1).sum =
      ∑ r ∈ (R.take i.1).toFinset, G.prob s r := by
    rw [← List.map_take, List.sum_toFinset _ htake_nodup]
  rw [hsum_list, htake_eq]
  unfold loadBefore
  have hfilter2 : (Finset.univ.filter fun r : Fin T ↦
      r.1 < r₀.1 ∧ ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s) =
      (Finset.univ.filter fun r : Fin T ↦ r.1 < r₀.1).filter fun r : Fin T ↦
        ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s := by
    ext r; simp
  rw [hfilter2, Finset.sum_filter]

/-- **Lemma 8 (`lem:x(s)Integral`) — general weighted/variable-`b_s` version**
(`arXiv:2411.16947`, §3 & App. A.1–A.2):
for any server `s` with capacity `b_s ≥ 1` and any realization `Z`,
`x̂(s) ≥ (w_s / (b_s * c)) * ∫ x in (-1)..(loadAfter G Z s - 1), balanceF b_s x`. -/
theorem lemma_xHat_integral {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) (hb : 1 ≤ G.cap s) :
    (G.weight s / ((G.cap s : ℝ) * compConst)) *
        (∫ x in (-1 : ℝ)..(loadAfter G Z s - 1), balanceF (G.cap s) x) ≤
      xHat G Z s := by
  set R := assignedReqs G Z s
  let ps : List ℝ := R.map fun r ↦ G.prob s r
  have hps : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    exact G.prob_mem_Icc s r
  have hRiem := (riemann_sum_ge_integral hb ps hps).1
  have hps_sum : ps.sum = loadAfter G Z s := (loadAfter_eq_assignedReqs_sum G Z s).symm
  rw [hps_sum] at hRiem
  -- Show `xHat G Z s = (w_s / (b_s * c)) * ∑ i, balanceF b_s (prefixSum ps i) * ps[i]`.
  have hx_eq : xHat G Z s =
      (G.weight s / ((G.cap s : ℝ) * compConst)) *
        ∑ i : Fin ps.length, balanceF (G.cap s) ((ps.take i.1).sum) * ps[i.1] := by
    have hsum_R : ∑ i : Fin ps.length, balanceF (G.cap s) ((ps.take i.1).sum) * ps[i.1] =
        ∑ r ∈ R.toFinset, G.prob s r * balanceF (G.cap s) (loadBefore G Z s r) := by
      have hlen_ps : ps.length = R.length := List.length_map _
      let e : Fin R.length ≃ Fin ps.length := finCongr hlen_ps.symm
      rw [← Fintype.sum_equiv e
        (fun i ↦ balanceF (G.cap s) ((ps.take i.1).sum) * G.prob s (R[i.1]))
        (fun j ↦ balanceF (G.cap s) ((ps.take j.1).sum) * ps[j.1])
        (fun i ↦ by
          have hget : ps[i.1]'(by rw [hlen_ps]; exact i.2) = G.prob s (R[i.1]) := by
            simp [ps]
          simp only [e, finCongr_apply, Fin.val_cast, hget])]
      have hcongr : ∑ i : Fin R.length, balanceF (G.cap s) ((ps.take i.1).sum) * G.prob s (R[i.1]) =
          ∑ i : Fin R.length, G.prob s (R[i.1]) * balanceF (G.cap s) (loadBefore G Z s (R[i.1])) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [assignedReqs_prefix_eq_loadBefore G Z s i, mul_comm]
      rw [hcongr]
      have hnodup : R.Nodup := (List.nodup_finRange T).filter _
      have hlist_fin (l : List (Fin T)) (f : Fin T → ℝ) :
          (l.map f).sum = ∑ i : Fin l.length, f l[i.1] := by
        induction l with
        | nil => simp
        | cons hd tl ihtl =>
          rw [List.map_cons, List.sum_cons, ihtl]
          exact (Fin.sum_univ_succ fun i : Fin (tl.length + 1) ↦ f (hd :: tl)[i.1]).symm
      rw [← hlist_fin R (fun r ↦ G.prob s r * balanceF (G.cap s) (loadBefore G Z s r)),
        List.sum_toFinset _ hnodup]
    have hR_finset : R.toFinset =
        Finset.univ.filter fun r : Fin T ↦
          ((stochasticBalance (S := S)).toOffline G).assignmentAt G Z r = some s := by
      ext r; simp [R, assignedReqs]
    rw [hsum_R, hR_finset, Finset.mul_sum]
    unfold xHat
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hx_eq]
  have hfac_nn : 0 ≤ G.weight s / ((G.cap s : ℝ) * compConst) := by
    have hw := G.weight_nonneg s
    have hc := compConst_pos.le
    positivity
  exact mul_le_mul_of_nonneg_left hRiem hfac_nn

/-- **Lemma 8 (`lem:x(s)Integral`) — Section 3 unweighted uniform-`b` specialization**. -/
theorem lemma_xHat_integral_unweighted {S : Type*} [LinearOrder S] {T b : ℕ}
    (hb : 1 ≤ b) (G : BMatchingInstance S T) (hcap : ∀ s, G.cap s = b)
    (hwt : ∀ s, G.weight s = 1) (Z : S × Fin T → Bool) (s : S) :
    (1 / ((b : ℝ) * compConst)) *
        (∫ x in (-1 : ℝ)..(loadAfter G Z s - 1), balanceF b x) ≤
      xHat G Z s := by
  have h := lemma_xHat_integral G Z s (by rw [hcap s]; exact hb)
  simpa [hcap s, hwt s] using h

/-! ### Lemma 9 (`lem:IdenticalExecutions`) and Lemma 10 (`lem:AssignmentsOfS`) -/

private theorem matchesOfHist_combineZ_false {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    ∀ (k : ℕ) (hk : k ≤ T),
      matchesOfHist (((stochasticBalance (S := S)).toOffline G).runHistoryUpTo G
        (combineZ s zRest (fun _ ↦ false)) k hk) s = 0 := by
  intro k hk
  set Ao := (stochasticBalance (S := S)).toOffline G
  set Z₀ := combineZ s zRest (fun _ ↦ false)
  induction k with
  | zero => simp
  | succ k ihk =>
    change matchesOfHist (Ao.runHistoryUpTo G Z₀ k (Nat.le_of_succ_le hk) ++
      [(Ao.assignmentAt G Z₀ ⟨k, hk⟩,
        match Ao.assignmentAt G Z₀ ⟨k, hk⟩ with | some u => Z₀ (u, ⟨k, hk⟩) | none => false)])
      s = 0
    rw [matchesOfHist_append, matchesOfHist_singleton, ihk (Nat.le_of_succ_le hk), zero_add]
    cases Ao.assignmentAt G Z₀ ⟨k, hk⟩ with
    | none => simp
    | some u =>
      by_cases hus : u = s
      · subst hus
        have hz0 : Z₀ (u, ⟨k, hk⟩) = false := by simp [Z₀]
        simp [hz0]
      · simp [hus]

/-- **Lemma 9 (`lem:IdenticalExecutions`)** (`arXiv:2411.16947`, §3 & App. A):
for any fixed realization `zRest` of all edges not incident to `s`, and any realization `zS` of
edges incident to `s`, as long as `s` still has remaining capacity (`matches < G.cap s`) before
step `t`, `StochasticBalance` makes the exact same sequence of assignments up through step `t` as
under `zS = fun _ ↦ false`, keeping all other servers' match counts and all servers' loads
identical. -/
theorem lemma_identical_executions {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) :
    let Ao := (stochasticBalance (S := S)).toOffline G
    let Z₀ := combineZ s zRest (fun _ ↦ false)
    let Z := combineZ s zRest zS
    ∀ (t : ℕ) (ht : t ≤ T),
      matchesOfHist (Ao.runHistoryUpTo G Z t ht) s < G.cap s →
      (∀ r : Fin T, r.1 < t → Ao.assignmentAt G Z r = Ao.assignmentAt G Z₀ r) ∧
      (∀ u : S, u ≠ s →
        matchesOfHist (Ao.runHistoryUpTo G Z t ht) u =
          matchesOfHist (Ao.runHistoryUpTo G Z₀ t ht) u) ∧
      (∀ u : S,
        loadOfEnrichedHist (DetOnlineAlg.enrichHist G (Ao.runHistoryUpTo G Z t ht)) u =
          loadOfEnrichedHist (DetOnlineAlg.enrichHist G (Ao.runHistoryUpTo G Z₀ t ht)) u) := by
  intro Ao Z₀ Z t
  -- First prove that if at step `t` all assignments `< t` agree and `s` has `< G.cap s` matches,
  -- then the assignment AT step `t` (`r = ⟨t, ht⟩`) ALSO agrees!
  have hstep_agree : ∀ (m : ℕ) (hm : m < T),
      (∀ r : Fin T, r.1 < m → Ao.assignmentAt G Z r = Ao.assignmentAt G Z₀ r) →
      (∀ u : S, u ≠ s →
        matchesOfHist (Ao.runHistoryUpTo G Z m (Nat.le_of_lt hm)) u =
          matchesOfHist (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm)) u) →
      matchesOfHist (Ao.runHistoryUpTo G Z m (Nat.le_of_lt hm)) s < G.cap s →
      Ao.assignmentAt G Z ⟨m, hm⟩ = Ao.assignmentAt G Z₀ ⟨m, hm⟩ := by
    intro m hm hprev_a hprev_m hlt_s
    have hlt_s0 : matchesOfHist (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm)) s < G.cap s := by
      have h0 : matchesOfHist (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm)) s = 0 :=
        matchesOfHist_combineZ_false G s zRest m (Nat.le_of_lt hm)
      omega
    have hload_eq (u : S) :
        loadOfEnrichedHist (DetOnlineAlg.enrichHist G
          (Ao.runHistoryUpTo G Z m (Nat.le_of_lt hm))) u =
        loadOfEnrichedHist (DetOnlineAlg.enrichHist G
          (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm))) u := by
      rw [loadOfEnrichedHist_runHistoryUpTo, loadOfEnrichedHist_runHistoryUpTo]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hprev_a r (Finset.mem_filter.mp hr).2]
    let r : Fin T := ⟨m, hm⟩
    have havail :
        (G.neighbors r).filter (fun u ↦
          matchesOfEnrichedHist (DetOnlineAlg.enrichHist G
            (Ao.runHistoryUpTo G Z m (Nat.le_of_lt hm))) u < G.cap u) =
        (G.neighbors r).filter (fun u ↦
          matchesOfEnrichedHist (DetOnlineAlg.enrichHist G
            (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm))) u < G.cap u) := by
      ext u
      simp only [Finset.mem_filter, matchesOfEnrichedHist_enrichHist]
      by_cases hus : u = s
      · subst hus; simp [hlt_s, hlt_s0]
      · simp [hprev_m u hus]
    have hchoose : Ao.choose r (Ao.runHistoryUpTo G Z m (Nat.le_of_lt hm)) =
        Ao.choose r (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm)) := by
      change argmaxOver _ _ = argmaxOver _ _
      rw [havail]
      congr 1
      ext u
      rw [hload_eq u]
    rw [DetOfflineAlg.assignmentAt_eq_admissibleStep,
      DetOfflineAlg.assignmentAt_eq_admissibleStep, hchoose]
    cases Ao.choose r (Ao.runHistoryUpTo G Z₀ m (Nat.le_of_lt hm)) with
    | none => rfl
    | some u =>
      simp only [admissibleStep_some]
      by_cases hus : u = s
      · subst hus; simp [hlt_s, hlt_s0]
      · simp [hprev_m u hus]
  -- Now prove the main claim by induction on `t`.
  induction t with
  | zero =>
    intro _ _
    exact ⟨fun r hr ↦ absurd hr (Nat.not_lt_zero _), fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    intro ht hlt_succ
    have hlt_prev : matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s < G.cap s := by
      have hle : matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s ≤
          matchesOfHist (Ao.runHistoryUpTo G Z (t + 1) ht) s := by
        change _ ≤ matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht) ++ [(_, _)]) s
        rw [matchesOfHist_append]
        exact Nat.le_add_right _ _
      omega
    obtain ⟨hprev_a, hprev_m, _⟩ := ih (Nat.le_of_succ_le ht) hlt_prev
    have hat_t : Ao.assignmentAt G Z ⟨t, ht⟩ = Ao.assignmentAt G Z₀ ⟨t, ht⟩ :=
      hstep_agree t ht hprev_a hprev_m hlt_prev
    have ha_all (r : Fin T) (hr : r.1 < t + 1) :
        Ao.assignmentAt G Z r = Ao.assignmentAt G Z₀ r := by
      by_cases hlt : r.1 < t
      · exact hprev_a r hlt
      · have hreq : r = ⟨t, ht⟩ := Fin.ext (by dsimp only; omega)
        subst hreq; exact hat_t
    refine ⟨ha_all, fun u hus ↦ ?_, fun u ↦ ?_⟩
    · change matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht) ++
          [(Ao.assignmentAt G Z ⟨t, ht⟩,
            match Ao.assignmentAt G Z ⟨t, ht⟩ with | some v => Z (v, ⟨t, ht⟩) | none => false)]) u =
        matchesOfHist (Ao.runHistoryUpTo G Z₀ t (Nat.le_of_succ_le ht) ++
          [(Ao.assignmentAt G Z₀ ⟨t, ht⟩,
            match Ao.assignmentAt G Z₀ ⟨t, ht⟩ with | some v => Z₀ (v, ⟨t, ht⟩) | none => false)]) u
      rw [matchesOfHist_append, matchesOfHist_append, hprev_m u hus, hat_t]
      congr 1
      cases Ao.assignmentAt G Z₀ ⟨t, ht⟩ with
      | none => rfl
      | some v =>
        by_cases hvu : v = u
        · subst hvu
          have hz_eq : Z (v, ⟨t, ht⟩) = Z₀ (v, ⟨t, ht⟩) := by
            simp [Z, Z₀, combineZ, hus]
          dsimp only
          rw [hz_eq]
        · simp [matchesOfHist_singleton, hvu]
    · rw [loadOfEnrichedHist_runHistoryUpTo, loadOfEnrichedHist_runHistoryUpTo]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ha_all r (Finset.mem_filter.mp hr).2]

/-- Also export the single-step extension of Lemma 9: if `s` has `< G.cap s` matches strictly before
request `r` arrives, then `assignmentAt G Z r = assignmentAt G Z₀ r`. -/
theorem lemma_identical_executions_step {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool)
    (r : Fin T)
    (hlt : matchesOfHist (((stochasticBalance (S := S)).toOffline G).runHistoryUpTo G
      (combineZ s zRest zS) r.1 (Nat.le_of_lt r.2)) s < G.cap s) :
    ((stochasticBalance (S := S)).toOffline G).assignmentAt G (combineZ s zRest zS) r =
      ((stochasticBalance (S := S)).toOffline G).assignmentAt G
        (combineZ s zRest (fun _ ↦ false)) r := by
  set Ao := (stochasticBalance (S := S)).toOffline G
  set Z₀ := combineZ s zRest (fun _ ↦ false)
  set Z := combineZ s zRest zS
  obtain ⟨_, hprev_m0, hprev_l0⟩ :=
    lemma_identical_executions G s zRest zS r.1 (Nat.le_of_lt r.2) hlt
  have hprev_m : ∀ u : S, u ≠ s →
      matchesOfHist (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)) u =
        matchesOfHist (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2)) u := hprev_m0
  have hprev_l : ∀ u : S,
      loadOfEnrichedHist (DetOnlineAlg.enrichHist G
        (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2))) u =
      loadOfEnrichedHist (DetOnlineAlg.enrichHist G
        (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2))) u := hprev_l0
  have hlt_s0 : matchesOfHist (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2)) s < G.cap s := by
    have h0 : matchesOfHist (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2)) s = 0 :=
      matchesOfHist_combineZ_false G s zRest r.1 (Nat.le_of_lt r.2)
    omega
  have havail :
      (G.neighbors r).filter (fun u ↦
        matchesOfEnrichedHist (DetOnlineAlg.enrichHist G
          (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2))) u < G.cap u) =
      (G.neighbors r).filter (fun u ↦
        matchesOfEnrichedHist (DetOnlineAlg.enrichHist G
          (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2))) u < G.cap u) := by
    ext u
    simp only [Finset.mem_filter, matchesOfEnrichedHist_enrichHist]
    by_cases hus : u = s
    · subst hus; simp [hlt, hlt_s0]
    · simp [hprev_m u hus]
  have hchoose : Ao.choose r (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)) =
      Ao.choose r (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2)) := by
    change argmaxOver _ _ = argmaxOver _ _
    rw [havail]
    congr 1; ext u; rw [hprev_l u]
  rw [DetOfflineAlg.assignmentAt_eq_admissibleStep,
    DetOfflineAlg.assignmentAt_eq_admissibleStep, hchoose]
  cases Ao.choose r (Ao.runHistoryUpTo G Z₀ r.1 (Nat.le_of_lt r.2)) with
  | none => rfl
  | some u =>
    simp only [admissibleStep_some]
    by_cases hus : u = s
    · subst hus; simp [hlt, hlt_s0]
    · simp [hprev_m u hus]

/-- The ordered list `R_s = [r_1, ..., r_k]` of requests assigned to `s` when `Z_s = 0`
(`arXiv:2411.16947`, Lemma 10). -/
@[expose] noncomputable def assignedList {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) : List (Fin T) :=
  assignedReqs G (combineZ s zRest (fun _ ↦ false)) s

theorem assignedList_eq_assignedReqs {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    assignedList G s zRest = assignedReqs G (combineZ s zRest (fun _ ↦ false)) s := rfl

/-- The 1-based stopping index `L_s ∈ {1, ..., k + 1}` (`arXiv:2411.16947`, Lemma 10):
the index of the request in `R_s` that produces the `b_s`-th success of `s`, or `k + 1` if there
are strictly fewer than `b_s` successes among `R_s`. -/
@[expose] noncomputable def stopIndex {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool)
    (zS : Fin T → Bool) : ℕ :=
  let R := assignedList G s zRest
  match (List.range R.length).find?
      (fun i ↦ decide (G.cap s ≤ (R.take (i + 1)).countP fun r ↦ zS r)) with
  | some i => i + 1
  | none => R.length + 1

/-- Range of `stopIndex`: `1 ≤ L_s ≤ k + 1`. -/
theorem stopIndex_bounds {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) :
    1 ≤ stopIndex G s zRest zS ∧ stopIndex G s zRest zS ≤ (assignedList G s zRest).length + 1 := by
  unfold stopIndex
  dsimp only
  cases h : (List.range (assignedList G s zRest).length).find?
      (fun i ↦ decide (G.cap s ≤ ((assignedList G s zRest).take (i + 1)).countP fun r ↦ zS r)) with
  | none =>
    dsimp only
    omega
  | some i =>
    have hmem := List.mem_of_find?_eq_some h
    have hi : i < (assignedList G s zRest).length := List.mem_range.mp hmem
    dsimp only
    omega

/-- Exact characterization of the event `L_s ≤ j` for `j ≤ k`:
`L_s ≤ j` iff at least `b_s` of the first `j` requests in `R_s` succeed under `zS`. -/
theorem stopIndex_le_iff {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (hb : 1 ≤ G.cap s)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool)
    {j : ℕ} (hj : j ≤ (assignedList G s zRest).length) :
    stopIndex G s zRest zS ≤ j ↔
      G.cap s ≤ ((assignedList G s zRest).take j).countP fun r ↦ zS r := by
  set R := assignedList G s zRest
  have hmono : ∀ a b, a ≤ b → (R.take a).countP (fun r ↦ zS r) ≤
      (R.take b).countP (fun r ↦ zS r) := by
    intro a b hab
    have hsub : R.take a <+: R.take b := by
      have : R.take a = (R.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
      rw [this]; exact List.take_prefix a _
    rcases hsub with ⟨t, ht⟩
    rw [← ht, List.countP_append]
    exact Nat.le_add_right _ _
  unfold stopIndex
  dsimp only
  cases h : (List.range R.length).find?
      (fun i ↦ decide (G.cap s ≤ (R.take (i + 1)).countP fun r ↦ zS r)) with
  | none =>
    dsimp only
    constructor
    · intro hle
      change R.length + 1 ≤ j at hle
      omega
    · intro hge
      cases j with
      | zero => simp at hge; omega
      | succ j' =>
        have hmem : j' ∈ List.range R.length := List.mem_range.mpr (by omega)
        have hfalse := List.find?_eq_none.mp h j' hmem
        simp [hge] at hfalse
  | some i =>
    have hspec := List.find?_eq_some_iff_append.mp h
    have hpred : G.cap s ≤ (R.take (i + 1)).countP fun r ↦ zS r := by
      simpa using hspec.1
    constructor
    · intro hle
      exact le_trans hpred (hmono (i + 1) j hle)
    · intro hge
      cases j with
      | zero => simp at hge; omega
      | succ j' =>
        by_contra hlt
        push Not at hlt
        have hj'_lt : j' < i := by omega
        -- `j'` appears strictly before `i` in `List.range R.length`!
        rcases hspec.2 with ⟨xs, ys, hrange, hnot⟩
        have hlen_xs : xs.length = i := by
          have hi_lt : i < R.length := by
            have : i ∈ List.range R.length := by rw [hrange]; simp
            exact List.mem_range.mp this
          have hget := congrArg (fun l ↦ l[xs.length]?) hrange
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero] at hget
          have hxs_lt : xs.length < R.length := by
            have := congrArg List.length hrange
            simp only [List.length_range, List.length_append, List.length_cons] at this
            omega
          rw [List.getElem?_range hxs_lt, Option.some.injEq] at hget
          exact hget
        have hj'_mem : j' ∈ xs := by
          have hj'_lt_xs : j' < xs.length := by omega
          have hget := congrArg (fun l ↦ l[j']?) hrange
          rw [List.getElem?_range (by omega), List.getElem?_append_left hj'_lt_xs] at hget
          have hget2 : xs[j'] = j' := by
            rw [List.getElem?_eq_getElem hj'_lt_xs, Option.some.injEq] at hget
            exact hget.symm
          rw [← hget2]
          exact List.getElem_mem _
        have hfalse := hnot j' hj'_mem
        simp [hge] at hfalse

/-- Master prefix identity behind **Lemma 10 (`lem:AssignmentsOfS`)**:
for `1 ≤ G.cap s`, the requests assigned to `s` under `combineZ s zRest zS` are precisely the
prefix `(assignedList G s zRest).take (min (stopIndex G s zRest zS)
(assignedList G s zRest).length)`. -/
theorem assignedReqs_eq_take_stopIndex {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (hb : 1 ≤ G.cap s)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) :
    assignedReqs G (combineZ s zRest zS) s =
      (assignedList G s zRest).take
        (min (stopIndex G s zRest zS) (assignedList G s zRest).length) := by
  set Ao := (stochasticBalance (S := S)).toOffline G
  set Z₀ := combineZ s zRest (fun _ ↦ false)
  set Z := combineZ s zRest zS
  set R := assignedList G s zRest
  set L := stopIndex G s zRest zS
  set m := min L R.length
  have hsorted : R.Pairwise (· < ·) := (List.pairwise_lt_finRange T).filter _
  -- Prove by induction on `t ≤ T` that:
  -- 1. If `t` is before the `m`-th request in `R` (or `m = R.length` and `L = R.length + 1`),
  --    then `matchesOfHist (Ao.runHistoryUpTo G Z t ht) s = (R.filter (·.1 < t)).countP zS`.
  -- Cleaner: show directly for every `r : Fin T`,
  -- `Ao.assignmentAt G Z r = some s ↔ r ∈ R.take m`, since both lists are filters of `finRange T`!
  have hmem_iff : ∀ t (ht : t ≤ T),
      (∀ r : Fin T, r.1 < t → (Ao.assignmentAt G Z r = some s ↔ r ∈ R.take m)) ∧
      matchesOfHist (Ao.runHistoryUpTo G Z t ht) s =
        ((R.take m).filter fun r ↦ decide (r.1 < t)).countP fun r ↦ zS r := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun r hr ↦ absurd hr (Nat.not_lt_zero _), ?_⟩
      simp
    | succ t ih =>
      intro ht
      obtain ⟨hprev_iff, hprev_cnt⟩ := ih (Nat.le_of_succ_le ht)
      let r : Fin T := ⟨t, ht⟩
      -- Compare `((R.take m).filter (·.1 < t)).countP zS` with `G.cap s`!
      have hfilt_take : ∃ p ≤ m, ((R.take m).filter fun x ↦ decide (x.1 < t)) = R.take p := by
        have haux : ∀ (l : List (Fin T)), l.Pairwise (· < ·) →
            ∃ p ≤ l.length, l.filter (fun x ↦ decide (x.1 < t)) = l.take p := by
          intro l hl
          induction l with
          | nil => exact ⟨0, le_rfl, rfl⟩
          | cons hd tl ihtl =>
            rw [List.pairwise_cons] at hl
            by_cases hhd : hd.1 < t
            · obtain ⟨p, hp, heq⟩ := ihtl hl.2
              exact ⟨p + 1, by simp; omega, by simp [hhd, heq]⟩
            · refine ⟨0, Nat.zero_le _, ?_⟩
              have hnil : tl.filter (fun x ↦ decide (x.1 < t)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx
                have hgt := hl.1 x hx
                simp only [decide_eq_true_eq]
                omega
              simp [hhd, hnil]
        obtain ⟨p, hp, heq⟩ := haux (R.take m) (hsorted.take)
        refine ⟨p, ?_, ?_⟩
        · rw [List.length_take] at hp; omega
        · rw [heq, List.take_take, Nat.min_eq_left (by rw [List.length_take] at hp; omega)]
      rcases hfilt_take with ⟨p, hpm, hfilt_eq⟩
      have hp_lt_iff :
          p < m ↔ ∃ hpm' : p < m, (R.take m)[p]'(by rw [List.length_take]; omega) ≥ r := by
        constructor
        · intro hlt
          refine ⟨hlt, ?_⟩
          by_contra hlt_r
          push Not at hlt_r
          have hmem_filt : (R.take m)[p]'(by rw [List.length_take]; omega) ∈
              (R.take m).filter fun x ↦ decide (x.1 < t) :=
            List.mem_filter.mpr ⟨List.getElem_mem _, decide_eq_true hlt_r⟩
          rw [hfilt_eq] at hmem_filt
          have hlen_lt : (R.take p).length = p := by rw [List.length_take]; omega
          rw [List.mem_iff_getElem] at hmem_filt
          rcases hmem_filt with ⟨q, hq, hqeq⟩
          have hq_lt : q < p := by omega
          have hlt_pq : R[q]'(by omega) < R[p]'(by omega) :=
            List.pairwise_iff_getElem.mp hsorted q p (by omega) (by omega) hq_lt
          simp only [List.getElem_take] at hqeq
          rw [hqeq] at hlt_pq
          exact lt_irrefl _ hlt_pq
        · rintro ⟨hlt, _⟩; exact hlt
      -- Key fact: if `p < m`, then `p < L`, so `(R.take p).countP zS < G.cap s`!
      have hcnt_lt_of_lt (hplt : p < m) :
          matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s < G.cap s := by
        rw [hprev_cnt, hfilt_eq]
        by_contra hge
        push Not at hge
        have hp_len : p ≤ R.length := le_trans hpm (Nat.min_le_right L R.length)
        have hLle : L ≤ p := (stopIndex_le_iff G s hb zRest zS hp_len).mpr hge
        omega
      -- Key fact: if `p = m` and `L ≤ R.length`, then `matches = G.cap s` (saturated)!
      have hcnt_eq_of_eq (hpeq : p = m) (hLle : L ≤ R.length) :
          G.cap s ≤ matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s := by
        rw [hprev_cnt, hfilt_eq, hpeq]
        have hmL : m = L := Nat.min_eq_left hLle
        rw [hmL]
        exact (stopIndex_le_iff G s hb zRest zS hLle).mp le_rfl
      -- Now determine `Ao.assignmentAt G Z r = some s ↔ r ∈ R.take m`!
      have hat_r : Ao.assignmentAt G Z r = some s ↔ r ∈ R.take m := by
        by_cases hsat : matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s < G.cap s
        · have heq_r : Ao.assignmentAt G Z r = Ao.assignmentAt G Z₀ r :=
            lemma_identical_executions_step G s zRest zS r hsat
          rw [heq_r]
          -- Under `Z₀`, `assignmentAt G Z₀ r = some s ↔ r ∈ R`.
          have hmemR_iff : Ao.assignmentAt G Z₀ r = some s ↔ r ∈ R := by
            simp [R, assignedList, assignedReqs, Ao, Z₀]
          rw [hmemR_iff]
          constructor
          · intro hrR
            -- Since `hsat`, either `p < m` (`r` is at index `p`, since all `< t` are in `R.take p`)
            -- or `p = m` and `L = R.length + 1`, so `m = R.length` and `R.take m = R`.
            by_cases hLgt : R.length < L
            · have hm_eq : m = R.length := Nat.min_eq_right (Nat.le_of_lt hLgt)
              rw [hm_eq, List.take_length]; exact hrR
            · have hLle : L ≤ R.length := not_lt.mp hLgt
              have hplt : p < m := by
                by_contra hge
                have hpeq : p = m := by omega
                have := hcnt_eq_of_eq hpeq hLle
                omega
              -- In `R`, every element `< r` is in `R.take p`, so `r` has index `p < m` in `R`!
              rw [List.mem_iff_getElem] at hrR
              rcases hrR with ⟨j, hj, hjeq⟩
              have hjp : j = p := by
                have hge_p : p ≤ j := by
                  by_contra hlt_p
                  push Not at hlt_p
                  have hmem_p : R[j]'hj ∈ R.take p := by
                    rw [List.mem_iff_getElem]
                    exact ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
                  rw [← hfilt_eq] at hmem_p
                  have := (List.mem_filter.mp hmem_p).2
                  rw [hjeq] at this
                  simp [r] at this
                have hle_p : j ≤ p := by
                  by_contra hgt_p
                  push Not at hgt_p
                  have hRp_lt : R[p]'(by omega) < R[j]'hj :=
                    List.pairwise_iff_getElem.mp hsorted p j (by omega) hj hgt_p
                  rw [hjeq] at hRp_lt
                  have hmem_filt :
                      R[p]'(by omega) ∈ (R.take m).filter fun x ↦ decide (x.1 < t) := by
                    refine List.mem_filter.mpr ⟨?_, decide_eq_true hRp_lt⟩
                    rw [List.mem_iff_getElem]
                    exact ⟨p, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
                  rw [hfilt_eq] at hmem_filt
                  rw [List.mem_iff_getElem] at hmem_filt
                  rcases hmem_filt with ⟨q, hq, hqeq⟩
                  have hq_lt : q < p := by rw [List.length_take] at hq; omega
                  have hlt_qp : R[q]'(by omega) < R[p]'(by omega) :=
                    List.pairwise_iff_getElem.mp hsorted q p (by omega) (by omega) hq_lt
                  simp only [List.getElem_take] at hqeq
                  rw [hqeq] at hlt_qp
                  exact lt_irrefl _ hlt_qp
                omega
              subst hjp
              rw [List.mem_iff_getElem]
              exact ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take, hjeq]⟩
          · intro hr_take
            exact List.mem_of_mem_take hr_take
        · -- `s` is already saturated before step `r`! So `Ao.assignmentAt G Z r ≠ some s`,
          -- and `p = m`, so every element of `R.take m` is strictly `< t`, hence `r ∉ R.take m`!
          have hnot_some : Ao.assignmentAt G Z r ≠ some s := by
            intro hsome
            have hlt_cap := (admissibleStep_eq_some_iff.mp hsome).2.2
            exact hsat hlt_cap
          have hpeq : p = m := by
            by_contra hne
            exact hsat (hcnt_lt_of_lt (by omega))
          have hnot_mem : r ∉ R.take m := by
            intro hr_mem
            rw [← hpeq, ← hfilt_eq] at hr_mem
            have := (List.mem_filter.mp hr_mem).2
            simp [r] at this
          simp [hnot_some, hnot_mem]
      -- Combine step `r` with `ih`!
      refine ⟨fun r' hr' ↦ ?_, ?_⟩
      · by_cases hlt : r'.1 < t
        · exact hprev_iff r' hlt
        · have hreq : r' = r := Fin.ext (by dsimp only [r]; omega)
          subst hreq; exact hat_r
      · -- Update match count on both sides.
        change matchesOfHist (Ao.runHistoryUpTo G Z t (Nat.le_of_succ_le ht) ++
            [(Ao.assignmentAt G Z r,
              match Ao.assignmentAt G Z r with | some u => Z (u, r) | none => false)]) s = _
        rw [matchesOfHist_append, matchesOfHist_singleton, hprev_cnt]
        have hstep_cnt : ((R.take m).filter fun x ↦ decide (x.1 < t + 1)).countP (fun x ↦ zS x) =
            ((R.take m).filter fun x ↦ decide (x.1 < t)).countP (fun x ↦ zS x) +
              if r ∈ R.take m ∧ zS r = true then 1 else 0 := by
          have hnodup_m : (R.take m).Nodup := ((List.nodup_finRange T).filter _).take
          have hAux (l : List (Fin T)) (hl : l.Nodup) :
              (l.filter fun x ↦ decide (x.1 < t + 1)).countP (fun x ↦ zS x) =
              (l.filter fun x ↦ decide (x.1 < t)).countP (fun x ↦ zS x) +
                if r ∈ l ∧ zS r = true then 1 else 0 := by
            induction l with
            | nil => simp
            | cons hd tl ihtl =>
              rw [List.nodup_cons] at hl
              rw [List.filter_cons, List.filter_cons]
              by_cases hdr : hd = r
              · subst hdr
                have hnot_tl : r ∉ tl := hl.1
                have ht1 : r.1 < t + 1 := Nat.lt_succ_self t
                have ht0 : ¬ r.1 < t := lt_irrefl t
                simp only [ht1, ht0, decide_true, decide_false, List.countP_cons,
                  List.mem_cons, true_or, true_and, hnot_tl, false_and, ↓reduceIte,
                  ihtl hl.2, add_zero]
                cases zS r <;> simp
              · have hne_t : hd.1 ≠ t := fun h ↦ hdr (Fin.ext h)
                have hiff_lt : hd.1 < t + 1 ↔ hd.1 < t := by omega
                by_cases hlt : hd.1 < t
                · have hlt1 : hd.1 < t + 1 := hiff_lt.mpr hlt
                  simp only [hlt1, hlt, decide_true, ↓reduceIte, List.countP_cons, List.mem_cons,
                    Ne.symm hdr, false_or, ihtl hl.2]
                  ring
                · have hlt1 : ¬ hd.1 < t + 1 := mt hiff_lt.mp hlt
                  simp only [hlt1, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                    List.mem_cons, Ne.symm hdr, false_or, ihtl hl.2]
          exact hAux (R.take m) hnodup_m
        rw [hstep_cnt]
        congr 1
        by_cases ha : Ao.assignmentAt G Z r = some s
        · have hmem : r ∈ R.take m := hat_r.mp ha
          have hzr : Z (s, r) = zS r := by simp [Z]
          simp [ha, hmem, hzr]
        · have hnot : r ∉ R.take m := mt hat_r.mpr ha
          cases hch : Ao.assignmentAt G Z r with
          | none => simp [hnot]
          | some u =>
            have hus : u ≠ s := fun h ↦ ha (by rw [hch, h])
            simp [hus, hnot]
  -- Both `assignedReqs G Z s` and `R.take m` are strictly increasing lists with the same elements!
  have hall := (hmem_iff T le_rfl).1
  have hsorted1 : (assignedReqs G Z s).Pairwise (· < ·) := (List.pairwise_lt_finRange T).filter _
  have hsorted2 : (R.take m).Pairwise (· < ·) := hsorted.take
  have hperm : (assignedReqs G Z s).Perm (R.take m) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange T).filter _)
      (((List.nodup_finRange T).filter _).take)).mpr fun r ↦ by
      change r ∈ assignedReqs G Z s ↔ r ∈ R.take m
      have h1 : r ∈ assignedReqs G Z s ↔ Ao.assignmentAt G Z r = some s := by
        simp [assignedReqs, Ao]
      rw [h1, hall r r.2]
  have heq_sorted : ∀ (l₁ l₂ : List (Fin T)),
      l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
    | cons a t₁ ih =>
      intro l₂ hp hs1 hs2
      cases l₂ with
      | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil a t₁)
      | cons b t₂ =>
        rw [List.pairwise_cons] at hs1 hs2
        have hba : b ≤ a := by
          rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | hmem
          · exact le_rfl
          · exact le_of_lt (hs2.1 a hmem)
        have hab : a ≤ b := by
          rcases List.mem_cons.mp (hp.mem_iff.mpr List.mem_cons_self) with rfl | hmem
          · exact le_rfl
          · exact le_of_lt (hs1.1 b hmem)
        have hEq : a = b := le_antisymm hab hba
        subst hEq
        congr 1
        exact ih t₂ ((List.perm_cons a).mp hp) hs1.2 hs2.2
  exact heq_sorted _ _ hperm hsorted1 hsorted2

/-- **Lemma 10 (`lem:AssignmentsOfS`)** (`arXiv:2411.16947`, §3 & App. A):
given `zRest` and `R_s = assignedList G s zRest` of length `k`,
1. For every `j < k`, `StochasticBalance` assigns `{r_1, ..., r_j}` to `s` iff `L_s = j`.
2. `StochasticBalance` assigns all of `R_s` to `s` iff `k ≤ L_s`. -/
theorem lemma_assignments_of_s {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (hb : 1 ≤ G.cap s)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) :
    (∀ j < (assignedList G s zRest).length,
      assignedReqs G (combineZ s zRest zS) s = (assignedList G s zRest).take j ↔
        stopIndex G s zRest zS = j) ∧
    (assignedReqs G (combineZ s zRest zS) s = assignedList G s zRest ↔
      (assignedList G s zRest).length ≤ stopIndex G s zRest zS) := by
  have htake := assignedReqs_eq_take_stopIndex G s hb zRest zS
  set R := assignedList G s zRest
  set L := stopIndex G s zRest zS
  constructor
  · intro j hj
    rw [htake]
    constructor
    · intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take] at hlen
      omega
    · intro hLj
      rw [hLj, Nat.min_eq_left (Nat.le_of_lt hj)]
  · rw [htake]
    constructor
    · intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take] at hlen
      omega
    · intro hkL
      rw [Nat.min_eq_right hkL, List.take_length]

end Papers.arxiv_2411_16947
