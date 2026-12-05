module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Forest Fire Process on `ℕ` with Delays and Burning Durations

Pathwise and measure-theoretic construction of the one-dimensional forest fire process on `ℕ`
with ignition at `0`, site-indexed tree-regrowth waiting times `ξ : ℕ → ℕ → ℝ`, burning durations
`θ : ℕ → ℕ → ℝ`, and spreading delays `Δ : ℕ → ℕ → ℝ`:

1. **Origin fire times**: `originFireTime` together with recurrence, positivity,
   strict monotonicity, and divergence to `∞`.
2. **Recursive site-to-site propagation and graphical non-crossing**: step-by-step propagation
   `fireReaches` and `fireArrivalTime` enforcing the
   non-overtaking barrier across edges `x → x + 1`, site fire counts and arrival sequences
   `siteFireCount`, `siteFireTime`, and
   `treeAppearanceTime`, strict separation of burning intervals, and strict
   non-crossing of graphical propagation arrows.
3. **Pathwise infinite site-burn theorem and regime characterizations**: unboundedness and
   divergence of `siteFireTime` at every site when regrowth sums diverge, together with clean
   characterizations for first-fire steps, instant burning (`θ = 0`) with delay monotonicity,
   constant delays (`θ = 0`, `Δ = const a`), and instant spread (`Δ = 0`).

(Occupancy, fire reach, finite-support locality, and joint measurability continue in
`Papers.arxiv-2411.13419.ForestFireOccupancy`, and the probabilistic model class and canonical
sample space are in `Papers.arxiv-2411.13419.ForestFireProcess`.)

## Main declarations

* `originFireTime`, `fireReaches`,
  `fireArrivalTime`, `siteFireCount`,
  `siteFireTime`, `treeAppearanceTime`,
  `effectiveSpreadStart`.
* `arrow_noncrossing_of_lt`,
  `exists_fireReaches_and_strictMono_and_tendsto_siteFireTime`,
  `fireReaches_and_arrival_mono_of_theta_zero`,
  `forall_fireReaches_zero_const_delay_iff`,
  `siteFireTime_le_succ_zero_delta`.

## Source correspondence

`revision1__1_.tex`:
* `\label{eq:nus}`: `originFireTime`, `originFireTime_def`,
  `originFireTime_succ`, `originFireTime_zero_right`.
* Section 1 items (1)–(5) and non-overtaking rule (lines 59–76):
  `fireReaches`, `fireArrivalTime`,
  `siteFireCount`, `siteFireTime`,
  `treeAppearanceTime`, `fireReaches_succ_iff`.
* Section 1.1 Remark 1.1 (lines 130–132): `arrow_noncrossing_of_lt`.
* `\label{t:infirexists}` (pathwise infinite site-burn induction, lines 180–193):
  `exists_fireReaches_and_strictMono_and_tendsto_siteFireTime`.
* `\label{t:ed}`, `\label{eqFin}`, `\label{t:tau0}` (regime reductions):
  `fireArrivalTime_const_delay`,
  `forall_fireReaches_zero_const_delay_iff`,
  `fireReaches_and_arrival_mono_of_theta_zero`,
  `fireReaches_succ_zero_delta_iff`,
  `siteFireTime_le_succ_zero_delta`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Origin Fire Times -/

section OriginFireTime

/-- Arrival time `(∑ j ∈ Finset.range k, (ξ 0 j + θ 0 j)) + ξ 0 k` of the `(k + 1)`-st origin fire
at site `0`. -/
noncomputable def originFireTime (ξ θ : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, (ξ 0 j + θ 0 j)) + ξ 0 k

/-- Definitional expansion of `originFireTime`. -/
theorem originFireTime_def (ξ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    originFireTime ξ θ k = (∑ j ∈ Finset.range k, (ξ 0 j + θ 0 j)) + ξ 0 k := by
  unfold originFireTime; rfl

@[simp, grind =]
theorem originFireTime_zero (ξ θ : ℕ → ℕ → ℝ) : originFireTime ξ θ 0 = ξ 0 0 := by
  simp [originFireTime]

@[simp, grind =]
theorem originFireTime_succ (ξ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    originFireTime ξ θ (k + 1) = originFireTime ξ θ k + θ 0 k + ξ 0 (k + 1) := by
  simp only [originFireTime, Finset.sum_range_succ]
  ring

@[simp, grind =]
theorem originFireTime_zero_right (ξ : ℕ → ℕ → ℝ) (k : ℕ) :
    originFireTime ξ 0 k = ∑ j ∈ Finset.range (k + 1), ξ 0 j := by
  simp [originFireTime, Finset.sum_range_succ]

/-- When burning durations at `0` are nonnegative before `k`, the `k`-th origin fire time bounds
the partial sum of the first `k + 1` regrowth times at `0` from above. -/
theorem sum_range_le_originFireTime {ξ θ : ℕ → ℕ → ℝ} {k : ℕ} (hθ : ∀ j < k, 0 ≤ θ 0 j) :
    ∑ j ∈ Finset.range (k + 1), ξ 0 j ≤ originFireTime ξ θ k := by
  rw [Finset.sum_range_succ, originFireTime]
  gcongr with j hj
  linarith [hθ j (Finset.mem_range.mp hj)]

/-- Under positive regrowth times and nonnegative burning durations at `0`, every origin fire time
is strictly positive. -/
theorem originFireTime_pos {ξ θ : ℕ → ℕ → ℝ} (hξ : ∀ j, 0 < ξ 0 j) (hθ : ∀ j, 0 ≤ θ 0 j)
    (k : ℕ) : 0 < originFireTime ξ θ k := by
  have hsum : 0 < ∑ j ∈ Finset.range (k + 1), ξ 0 j :=
    Finset.sum_pos (fun j _ ↦ hξ j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  exact hsum.trans_le (sum_range_le_originFireTime fun j _ ↦ hθ j)

/-- When `0 < ξ 0 (k + 1)`, the `(k + 1)`-st burning interval at `0` ends strictly before the
`(k + 2)`-nd origin fire starts. -/
theorem originFireTime_add_lt_succ {ξ θ : ℕ → ℕ → ℝ} {k : ℕ} (hξ : 0 < ξ 0 (k + 1)) :
    originFireTime ξ θ k + θ 0 k < originFireTime ξ θ (k + 1) := by
  rw [originFireTime_succ]
  linarith

/-- Under positive regrowth times and nonnegative burning durations at `0`, `originFireTime ξ θ`
is strictly monotone. -/
theorem strictMono_originFireTime {ξ θ : ℕ → ℕ → ℝ} (hξ : ∀ j, 0 < ξ 0 j)
    (hθ : ∀ j, 0 ≤ θ 0 j) : StrictMono (originFireTime ξ θ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := hθ k
    have h2 := originFireTime_add_lt_succ (ξ := ξ) (θ := θ) (hξ (k + 1))
    linarith

/-- If partial sums of regrowth times at `0` diverge to `∞` and burning durations at `0` are
nonnegative, then `originFireTime ξ θ` diverges to `∞`. -/
theorem tendsto_originFireTime_atTop {ξ θ : ℕ → ℕ → ℝ}
    (hdiv : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, ξ 0 j) atTop atTop)
    (hθ : ∀ j, 0 ≤ θ 0 j) : Tendsto (originFireTime ξ θ) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ sum_range_le_originFireTime fun j _ ↦ hθ j)
    (hdiv.comp (tendsto_add_atTop_nat 1))

end OriginFireTime

/-! ### 2. Recursive Propagation, Site Fire Times, and Graphical Non-Crossing -/

section Propagation

private structure EdgeState where
  srcCount : ℕ
  dstCount : ℕ
  barrier : ℝ
  lastBurnEnd : ℝ

private noncomputable def edgeProp (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (st : EdgeState) (t : ℝ) :
    Prop :=
  let i := st.srcCount
  let j := st.dstCount
  let τ := st.lastBurnEnd + ξ (x + 1) j
  let s := if i = 0 then t + Δ x i else max st.barrier (t + Δ x i)
  let e := t + Δ x i + θ x i
  (θ x i = 0 ∧ (i = 0 ∨ st.barrier < t + Δ x i) ∧ τ ≤ t + Δ x i) ∨
    (0 < θ x i ∧ s < e ∧ τ < e)

private noncomputable def edgeStep (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (st : EdgeState) (rk : Bool)
    (t : ℝ) : EdgeState × Bool × ℝ := by
  classical
  exact if ¬ rk then
    (st, false, 0)
  else
    let i := st.srcCount
    let j := st.dstCount
    let τ := st.lastBurnEnd + ξ (x + 1) j
    let s := if i = 0 then t + Δ x i else max st.barrier (t + Δ x i)
    let e := t + Δ x i + θ x i
    let b' := if i = 0 then e else max st.barrier e
    if edgeProp ξ θ Δ x st t then
      (⟨i + 1, j + 1, b', max τ s + θ (x + 1) j⟩, true, max τ s)
    else
      (⟨i + 1, j, b', st.lastBurnEnd⟩, false, 0)

private lemma edgeStep_of_false (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (st : EdgeState) (t : ℝ) :
    edgeStep ξ θ Δ x st false t = (st, false, 0) := by
  classical
  simp [edgeStep]

private lemma edgeStep_of_true_pos {ξ θ Δ : ℕ → ℕ → ℝ} {x : ℕ} {st : EdgeState} {t : ℝ}
    (hp : edgeProp ξ θ Δ x st t) :
    edgeStep ξ θ Δ x st true t =
      (⟨st.srcCount + 1, st.dstCount + 1,
          if st.srcCount = 0 then t + Δ x st.srcCount + θ x st.srcCount
          else max st.barrier (t + Δ x st.srcCount + θ x st.srcCount),
          max (st.lastBurnEnd + ξ (x + 1) st.dstCount)
            (if st.srcCount = 0 then t + Δ x st.srcCount
             else max st.barrier (t + Δ x st.srcCount)) + θ (x + 1) st.dstCount⟩,
        true,
        max (st.lastBurnEnd + ξ (x + 1) st.dstCount)
          (if st.srcCount = 0 then t + Δ x st.srcCount
           else max st.barrier (t + Δ x st.srcCount))) := by
  classical
  simp [edgeStep, hp]

private lemma edgeStep_of_true_neg {ξ θ Δ : ℕ → ℕ → ℝ} {x : ℕ} {st : EdgeState} {t : ℝ}
    (hp : ¬ edgeProp ξ θ Δ x st t) :
    edgeStep ξ θ Δ x st true t =
      (⟨st.srcCount + 1, st.dstCount,
          if st.srcCount = 0 then t + Δ x st.srcCount + θ x st.srcCount
          else max st.barrier (t + Δ x st.srcCount + θ x st.srcCount),
          st.lastBurnEnd⟩,
        false, 0) := by
  classical
  simp [edgeStep, hp]

private noncomputable def edgeState (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (prev : ℕ → Bool × ℝ) :
    ℕ → EdgeState
  | 0 => ⟨0, 0, 0, 0⟩
  | k + 1 => (edgeStep ξ θ Δ x (edgeState ξ θ Δ x prev k) (prev k).1 (prev k).2).1

private noncomputable def siteStream (ξ θ Δ : ℕ → ℕ → ℝ) : ℕ → ℕ → Bool × ℝ
  | 0, k => (true, originFireTime ξ θ k)
  | x + 1, k =>
      let prev := siteStream ξ θ Δ x
      (edgeStep ξ θ Δ x (edgeState ξ θ Δ x prev k) (prev k).1 (prev k).2).2

/-- Predicate stating that the `(k + 1)`-st origin fire propagates as far as site `x`. -/
def fireReaches (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) : Prop :=
  (siteStream ξ θ Δ x k).1 = true

/-- Arrival time of the `(k + 1)`-st origin fire at site `x` (equal to `0` if that origin fire does
not reach `x`). -/
noncomputable def fireArrivalTime (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) : ℝ :=
  (siteStream ξ θ Δ x k).2

/-- Number of earlier origin fires `r < k` that reached site `x`. -/
noncomputable def siteFireCount (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) : ℕ := by
  classical
  exact ((Finset.range k).filter (fireReaches ξ θ Δ x)).card

/-- Arrival time of the `(i + 1)`-st fire to burn site `x`, or `0` if fewer than `i + 1` fires
ever reach `x`. -/
noncomputable def siteFireTime (ξ θ Δ : ℕ → ℕ → ℝ) (x i : ℕ) : ℝ := by
  classical
  exact if h : ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k then
    fireArrivalTime ξ θ Δ x (Nat.find h)
  else 0

/-- Appearance time of the `(j + 1)`-st tree at site `x`: `ξ x 0` for `j = 0` and
`siteFireTime ξ θ Δ x (j - 1) + θ x (j - 1) + ξ x j` for `j ≥ 1`. -/
noncomputable def treeAppearanceTime (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) : ℕ → ℝ
  | 0 => ξ x 0
  | j + 1 => siteFireTime ξ θ Δ x j + θ x j + ξ x (j + 1)

/-- Effective earliest time at which the `(i + 1)`-st fire at site `x` can ignite site `x + 1`,
equal to the maximum of `siteFireTime ξ θ Δ x i + Δ x i` and prior barrier end times
`siteFireTime ξ θ Δ x r + Δ x r + θ x r` for `r < i`. -/
noncomputable def effectiveSpreadStart (ξ θ Δ : ℕ → ℕ → ℝ) (x i : ℕ) : ℝ :=
  (insert (siteFireTime ξ θ Δ x i + Δ x i)
    ((Finset.range i).image fun r ↦ siteFireTime ξ θ Δ x r + Δ x r + θ x r)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional expansion of `siteFireCount`. -/
theorem siteFireCount_def (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    siteFireCount ξ θ Δ x k =
      have := Classical.propDecidable; ((Finset.range k).filter (fireReaches ξ θ Δ x)).card := by
  unfold siteFireCount; rfl

/-- Definitional characterization of `treeAppearanceTime`. -/
theorem treeAppearanceTime_def (ξ θ Δ : ℕ → ℕ → ℝ) (x j : ℕ) :
    treeAppearanceTime ξ θ Δ x j =
      if j = 0 then ξ x 0 else siteFireTime ξ θ Δ x (j - 1) + θ x (j - 1) + ξ x j := by
  cases j <;> rfl

/-- Definitional expansion of `effectiveSpreadStart`. -/
theorem effectiveSpreadStart_def (ξ θ Δ : ℕ → ℕ → ℝ) (x i : ℕ) :
    effectiveSpreadStart ξ θ Δ x i =
      (insert (siteFireTime ξ θ Δ x i + Δ x i)
        ((Finset.range i).image fun r ↦ siteFireTime ξ θ Δ x r + Δ x r + θ x r)).max'
        (Finset.insert_nonempty _ _) := by
  unfold effectiveSpreadStart; rfl

@[simp]
theorem fireReaches_zero (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) : fireReaches ξ θ Δ 0 k := by
  unfold fireReaches siteStream; rfl

@[simp, grind =]
theorem fireArrivalTime_zero (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    fireArrivalTime ξ θ Δ 0 k = originFireTime ξ θ k := by
  unfold fireArrivalTime siteStream; rfl

@[simp, grind =]
theorem treeAppearanceTime_zero (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) :
    treeAppearanceTime ξ θ Δ x 0 = ξ x 0 := by
  unfold treeAppearanceTime; rfl

@[simp, grind =]
theorem treeAppearanceTime_succ (ξ θ Δ : ℕ → ℕ → ℝ) (x j : ℕ) :
    treeAppearanceTime ξ θ Δ x (j + 1) = siteFireTime ξ θ Δ x j + θ x j + ξ x (j + 1) := by
  unfold treeAppearanceTime; rfl

@[simp, grind =]
theorem effectiveSpreadStart_zero (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) :
    effectiveSpreadStart ξ θ Δ x 0 = siteFireTime ξ θ Δ x 0 + Δ x 0 := by
  simp [effectiveSpreadStart]

theorem effectiveSpreadStart_le_iff {ξ θ Δ : ℕ → ℕ → ℝ} {x i : ℕ} {b : ℝ} :
    effectiveSpreadStart ξ θ Δ x i ≤ b ↔
      siteFireTime ξ θ Δ x i + Δ x i ≤ b ∧
        ∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤ b := by
  simp [effectiveSpreadStart]

theorem effectiveSpreadStart_lt_iff {ξ θ Δ : ℕ → ℕ → ℝ} {x i : ℕ} {b : ℝ} :
    effectiveSpreadStart ξ θ Δ x i < b ↔
      siteFireTime ξ θ Δ x i + Δ x i < b ∧
        ∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r < b := by
  simp [effectiveSpreadStart]

theorem le_effectiveSpreadStart_self (ξ θ Δ : ℕ → ℕ → ℝ) (x i : ℕ) :
    siteFireTime ξ θ Δ x i + Δ x i ≤ effectiveSpreadStart ξ θ Δ x i := by
  unfold effectiveSpreadStart
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_effectiveSpreadStart_of_lt {ξ θ Δ : ℕ → ℕ → ℝ} {x r i : ℕ} (hr : r < i) :
    siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤ effectiveSpreadStart ξ θ Δ x i := by
  unfold effectiveSpreadStart
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, (rfl :
      siteFireTime ξ θ Δ x r + Δ x r + θ x r = siteFireTime ξ θ Δ x r + Δ x r + θ x r)⟩))

/-- If an origin fire does not reach site `x`, its arrival time at `x` is `0`. -/
theorem fireArrivalTime_eq_zero_of_not_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (h : ¬ fireReaches ξ θ Δ x k) : fireArrivalTime ξ θ Δ x k = 0 := by
  cases x with
  | zero => exact False.elim (h (fireReaches_zero ξ θ Δ k))
  | succ x =>
    dsimp only [fireReaches, fireArrivalTime, siteStream] at h ⊢
    by_cases hrk : (siteStream ξ θ Δ x k).1 = true
    · rw [hrk] at h ⊢
      by_cases hp : edgeProp ξ θ Δ x (edgeState ξ θ Δ x (siteStream ξ θ Δ x) k)
          (siteStream ξ θ Δ x k).2
      · rw [edgeStep_of_true_pos hp] at h
        exact False.elim (h rfl)
      · rw [edgeStep_of_true_neg hp]
    · have hfalse : (siteStream ξ θ Δ x k).1 = false := Bool.eq_false_iff.mpr hrk
      rw [hfalse, edgeStep_of_false]

/-- Propagation to site `x + 1` requires reaching site `x`. -/
theorem fireReaches_of_succ {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (h : fireReaches ξ θ Δ (x + 1) k) : fireReaches ξ θ Δ x k := by
  dsimp only [fireReaches, siteStream, edgeStep] at h ⊢
  by_contra hnr
  simp [hnr] at h

/-- If origin fire `k` reaches site `y`, then it reaches every site `x ≤ y`. -/
theorem fireReaches_mono_left {ξ θ Δ : ℕ → ℕ → ℝ} {x y k : ℕ} (hxy : x ≤ y)
    (hy : fireReaches ξ θ Δ y k) : fireReaches ξ θ Δ x k := by
  induction y, hxy using Nat.le_induction with
  | base => exact hy
  | succ m _ ih => exact ih (fireReaches_of_succ hy)

@[simp, grind =]
theorem siteFireCount_zero (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) : siteFireCount ξ θ Δ x 0 = 0 := by
  classical
  simp [siteFireCount]

@[simp, grind =]
theorem siteFireCount_zero_left (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) : siteFireCount ξ θ Δ 0 k = k := by
  classical
  simp [siteFireCount]

/-- When origin fire `k` reaches site `x`, `siteFireCount` increments by `1` at `k + 1`. -/
theorem siteFireCount_succ_of_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (h : fireReaches ξ θ Δ x k) :
    siteFireCount ξ θ Δ x (k + 1) = siteFireCount ξ θ Δ x k + 1 := by
  classical
  rw [siteFireCount, Finset.range_add_one, Finset.filter_insert]
  rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  exact Finset.card_insert_of_notMem fun hm ↦
    (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

/-- When origin fire `k` does not reach site `x`, `siteFireCount` is unchanged at `k + 1`. -/
theorem siteFireCount_succ_of_not_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (h : ¬ fireReaches ξ θ Δ x k) :
    siteFireCount ξ θ Δ x (k + 1) = siteFireCount ξ θ Δ x k := by
  classical
  simp [siteFireCount, Finset.range_add_one, Finset.filter_insert, h]

/-- `siteFireCount ξ θ Δ x` is monotone in the origin fire index `k`. -/
theorem monotone_siteFireCount (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) :
    Monotone (siteFireCount ξ θ Δ x) := by
  intro k₁ k₂ hk
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk))

/-- Every site fire count up to `k` is at most `k`. -/
theorem siteFireCount_le_self (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    siteFireCount ξ θ Δ x k ≤ k := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

/-- At every step `k`, at most as many prior fires reached `x + 1` as reached `x`. -/
theorem siteFireCount_succ_le (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    siteFireCount ξ θ Δ (x + 1) k ≤ siteFireCount ξ θ Δ x k := by
  classical
  refine Finset.card_le_card fun r hr ↦ ?_
  rw [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, fireReaches_of_succ hr.2⟩

/-- If `k₁ < k₂` and origin fire `k₁` reaches site `x`, then strictly fewer prior fires reached `x`
before `k₁` than before `k₂`. -/
theorem siteFireCount_lt_of_lt {ξ θ Δ : ℕ → ℕ → ℝ} {x k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (h₁ : fireReaches ξ θ Δ x k₁) : siteFireCount ξ θ Δ x k₁ < siteFireCount ξ θ Δ x k₂ := by
  calc siteFireCount ξ θ Δ x k₁
      < siteFireCount ξ θ Δ x k₁ + 1 := Nat.lt_succ_self _
    _ = siteFireCount ξ θ Δ x (k₁ + 1) := (siteFireCount_succ_of_fireReaches h₁).symm
    _ ≤ siteFireCount ξ θ Δ x k₂ := monotone_siteFireCount ξ θ Δ x hlt

private lemma siteFireCount_inj_of_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {x k₁ k₂ : ℕ}
    (h₁ : fireReaches ξ θ Δ x k₁) (h₂ : fireReaches ξ θ Δ x k₂)
    (hc : siteFireCount ξ θ Δ x k₁ = siteFireCount ξ θ Δ x k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hc (siteFireCount_lt_of_lt hlt h₁).ne
  · rfl
  · exact absurd hc.symm (siteFireCount_lt_of_lt hgt h₂).ne

/-- Every index `r < siteFireCount ξ θ Δ x k` is realized by a unique origin fire `m < k` reaching
site `x`. -/
theorem exists_lt_siteFireCount_eq {ξ θ Δ : ℕ → ℕ → ℝ} {x k r : ℕ}
    (hr : r < siteFireCount ξ θ Δ x k) :
    ∃ m < k, siteFireCount ξ θ Δ x m = r ∧ fireReaches ξ θ Δ x m := by
  induction k with
  | zero => simp at hr
  | succ k ih =>
    by_cases hk : fireReaches ξ θ Δ x k
    · rw [siteFireCount_succ_of_fireReaches hk] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · obtain ⟨m, hmk, hmc, hmr⟩ := ih hlt
        exact ⟨m, Nat.lt_succ_of_lt hmk, hmc, hmr⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl, hk⟩
    · rw [siteFireCount_succ_of_not_fireReaches hk] at hr
      obtain ⟨m, hmk, hmc, hmr⟩ := ih hr
      exact ⟨m, Nat.lt_succ_of_lt hmk, hmc, hmr⟩

/-- Characterization of `siteFireTime` via `Classical.choose`. -/
theorem siteFireTime_def (ξ θ Δ : ℕ → ℕ → ℝ) (x i : ℕ) :
    siteFireTime ξ θ Δ x i =
      @dite ℝ (∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k)
        (Classical.propDecidable _)
        (fun h ↦ fireArrivalTime ξ θ Δ x (Classical.choose h))
        (fun _ ↦ 0) := by
  classical
  unfold siteFireTime
  split_ifs with h
  · have h1 := Nat.find_spec h
    have h2 := Classical.choose_spec h
    exact congrArg (fireArrivalTime ξ θ Δ x)
      (siteFireCount_inj_of_fireReaches h1.2 h2.2 (h1.1.trans h2.1.symm))
  · rfl

/-- If origin fire `k` reaches site `x` with `siteFireCount ξ θ Δ x k = i`, then
`siteFireTime ξ θ Δ x i = fireArrivalTime ξ θ Δ x k`. -/
theorem siteFireTime_eq_fireArrivalTime {ξ θ Δ : ℕ → ℕ → ℝ} {x k i : ℕ}
    (hc : siteFireCount ξ θ Δ x k = i) (hr : fireReaches ξ θ Δ x k) :
    siteFireTime ξ θ Δ x i = fireArrivalTime ξ θ Δ x k := by
  classical
  have hex : ∃ m, siteFireCount ξ θ Δ x m = i ∧ fireReaches ξ θ Δ x m := ⟨k, hc, hr⟩
  unfold siteFireTime
  rw [dite_eq_left hex]
  obtain ⟨hc', hr'⟩ := Nat.find_spec hex
  have huniq : Nat.find hex = k := siteFireCount_inj_of_fireReaches hr' hr (hc'.trans hc.symm)
  exact congrArg (fireArrivalTime ξ θ Δ x) huniq

/-- Whenever origin fire `k` reaches site `x`, its arrival time equals `siteFireTime` at
`siteFireCount ξ θ Δ x k`. -/
theorem fireArrivalTime_eq_siteFireTime {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hr : fireReaches ξ θ Δ x k) :
    fireArrivalTime ξ θ Δ x k = siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) :=
  (siteFireTime_eq_fireArrivalTime rfl hr).symm

@[simp, grind =]
theorem siteFireTime_zero_left (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    siteFireTime ξ θ Δ 0 k = originFireTime ξ θ k :=
  siteFireTime_eq_fireArrivalTime (siteFireCount_zero_left ξ θ Δ k) (fireReaches_zero ξ θ Δ k)

private lemma edgeState_invariants (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    let st := edgeState ξ θ Δ x (siteStream ξ θ Δ x) k
    let i := siteFireCount ξ θ Δ x k
    let j := siteFireCount ξ θ Δ (x + 1) k
    st.srcCount = i ∧
      st.dstCount = j ∧
      st.lastBurnEnd + ξ (x + 1) j = treeAppearanceTime ξ θ Δ (x + 1) j ∧
      (∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤ st.barrier) ∧
      (0 < i → ∃ r < i, st.barrier = siteFireTime ξ θ Δ x r + Δ x r + θ x r) := by
  induction k with
  | zero =>
    simp [edgeState]
  | succ k ih =>
    rcases ih with ⟨hsrc, hdst, hburn, hbar_le, hbar_ex⟩
    set st := edgeState ξ θ Δ x (siteStream ξ θ Δ x) k
    set i := siteFireCount ξ θ Δ x k
    set j := siteFireCount ξ θ Δ (x + 1) k
    by_cases hrk : fireReaches ξ θ Δ x k
    · have hrk_bool : (siteStream ξ θ Δ x k).1 = true := hrk
      have ht : (siteStream ξ θ Δ x k).2 = siteFireTime ξ θ Δ x i :=
        fireArrivalTime_eq_siteFireTime hrk
      have hsrc_succ : siteFireCount ξ θ Δ x (k + 1) = i + 1 :=
        siteFireCount_succ_of_fireReaches hrk
      have hb'_le : ∀ r < i + 1, siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤
          if i = 0 then siteFireTime ξ θ Δ x i + Δ x i + θ x i
          else max st.barrier (siteFireTime ξ θ Δ x i + Δ x i + θ x i) := by
        intro r hr
        by_cases hi0 : i = 0
        · simp only [hi0, ↓reduceIte]
          obtain rfl : r = 0 := by omega
          exact le_rfl
        · simp only [hi0, ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact (hbar_le r hlt).trans (le_max_left _ _)
          · exact le_max_right _ _
      have hb'_ex : 0 < i + 1 → ∃ r < i + 1,
          (if i = 0 then siteFireTime ξ θ Δ x i + Δ x i + θ x i
           else max st.barrier (siteFireTime ξ θ Δ x i + Δ x i + θ x i)) =
            siteFireTime ξ θ Δ x r + Δ x r + θ x r := by
        intro _
        by_cases hi0 : i = 0
        · exact ⟨0, Nat.zero_lt_succ i, by simp [hi0]⟩
        · simp only [hi0, ↓reduceIte]
          rcases le_total st.barrier (siteFireTime ξ θ Δ x i + Δ x i + θ x i) with hle | hge
          · exact ⟨i, Nat.lt_succ_self i, max_eq_right hle⟩
          · obtain ⟨r, hri, hr_eq⟩ := hbar_ex (Nat.pos_of_ne_zero hi0)
            exact ⟨r, Nat.lt_succ_of_lt hri, (max_eq_left hge).trans hr_eq⟩
      by_cases hp : edgeProp ξ θ Δ x st (siteStream ξ θ Δ x k).2
      · have hr1 : fireReaches ξ θ Δ (x + 1) k := by
          dsimp only [fireReaches, siteStream]
          rw [hrk_bool, edgeStep_of_true_pos hp]
        have hdst_succ : siteFireCount ξ θ Δ (x + 1) (k + 1) = j + 1 :=
          siteFireCount_succ_of_fireReaches hr1
        have harr1 : fireArrivalTime ξ θ Δ (x + 1) k = siteFireTime ξ θ Δ (x + 1) j :=
          fireArrivalTime_eq_siteFireTime hr1
        have harr1_val : fireArrivalTime ξ θ Δ (x + 1) k =
            max (st.lastBurnEnd + ξ (x + 1) st.dstCount)
              (if st.srcCount = 0 then (siteStream ξ θ Δ x k).2 + Δ x st.srcCount
               else max st.barrier ((siteStream ξ θ Δ x k).2 + Δ x st.srcCount)) := by
          dsimp only [fireArrivalTime, siteStream]
          rw [hrk_bool, edgeStep_of_true_pos hp]
        have hst_succ : edgeState ξ θ Δ x (siteStream ξ θ Δ x) (k + 1) =
            ⟨st.srcCount + 1, st.dstCount + 1,
              if st.srcCount = 0 then (siteStream ξ θ Δ x k).2 + Δ x st.srcCount + θ x st.srcCount
              else max st.barrier ((siteStream ξ θ Δ x k).2 + Δ x st.srcCount + θ x st.srcCount),
              fireArrivalTime ξ θ Δ (x + 1) k + θ (x + 1) st.dstCount⟩ := by
          dsimp only [edgeState]
          rw [hrk_bool, edgeStep_of_true_pos hp, harr1_val]
        rw [hst_succ, hsrc_succ, hdst_succ]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; exact congrArg (· + 1) hsrc
        · dsimp only; exact congrArg (· + 1) hdst
        · dsimp only; rw [harr1, hdst, treeAppearanceTime_succ]
        · dsimp only; rwa [hsrc, ht]
        · dsimp only; rwa [hsrc, ht]
      · have hnr1 : ¬ fireReaches ξ θ Δ (x + 1) k := by
          dsimp only [fireReaches, siteStream]
          rw [hrk_bool, edgeStep_of_true_neg hp]
          exact Bool.false_ne_true
        have hdst_succ : siteFireCount ξ θ Δ (x + 1) (k + 1) = j :=
          siteFireCount_succ_of_not_fireReaches hnr1
        have hst_succ : edgeState ξ θ Δ x (siteStream ξ θ Δ x) (k + 1) =
            ⟨st.srcCount + 1, st.dstCount,
              if st.srcCount = 0 then (siteStream ξ θ Δ x k).2 + Δ x st.srcCount + θ x st.srcCount
              else max st.barrier ((siteStream ξ θ Δ x k).2 + Δ x st.srcCount + θ x st.srcCount),
              st.lastBurnEnd⟩ := by
          dsimp only [edgeState]
          rw [hrk_bool, edgeStep_of_true_neg hp]
        rw [hst_succ, hsrc_succ, hdst_succ]
        refine ⟨?_, hdst, hburn, ?_, ?_⟩
        · dsimp only; exact congrArg (· + 1) hsrc
        · dsimp only; rwa [hsrc, ht]
        · dsimp only; rwa [hsrc, ht]
    · have hrk_bool : ¬ ((siteStream ξ θ Δ x k).1 = true) := hrk
      have hnr1 : ¬ fireReaches ξ θ Δ (x + 1) k := fun h ↦ hrk (fireReaches_of_succ h)
      have hsrc_succ : siteFireCount ξ θ Δ x (k + 1) = i :=
        siteFireCount_succ_of_not_fireReaches hrk
      have hdst_succ : siteFireCount ξ θ Δ (x + 1) (k + 1) = j :=
        siteFireCount_succ_of_not_fireReaches hnr1
      have hst_eq : edgeState ξ θ Δ x (siteStream ξ θ Δ x) (k + 1) = st := by
        dsimp only [edgeState]
        have hfalse : (siteStream ξ θ Δ x k).1 = false := Bool.eq_false_iff.mpr hrk_bool
        rw [hfalse, edgeStep_of_false]
      rw [hst_eq, hsrc_succ, hdst_succ]
      exact ⟨hsrc, hdst, hburn, hbar_le, hbar_ex⟩

private lemma barrier_lt_iff (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) (b : ℝ) :
    (siteFireCount ξ θ Δ x k = 0 ∨
        (edgeState ξ θ Δ x (siteStream ξ θ Δ x) k).barrier < b) ↔
      ∀ r < siteFireCount ξ θ Δ x k, siteFireTime ξ θ Δ x r + Δ x r + θ x r < b := by
  obtain ⟨_, _, _, hle, hex⟩ := edgeState_invariants ξ θ Δ x k
  set i := siteFireCount ξ θ Δ x k
  rcases eq_or_ne i 0 with hi | hi
  · simp [hi]
  · simp only [hi, false_or]
    refine ⟨fun hb r hr ↦ (hle r hr).trans_lt hb, fun hall ↦ ?_⟩
    obtain ⟨r, hri, hreq⟩ := hex (Nat.pos_of_ne_zero hi)
    rw [hreq]
    exact hall r hri

private lemma edge_s_eq_effectiveSpreadStart (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    let st := edgeState ξ θ Δ x (siteStream ξ θ Δ x) k
    let i := siteFireCount ξ θ Δ x k
    (if i = 0 then siteFireTime ξ θ Δ x i + Δ x i
     else max st.barrier (siteFireTime ξ θ Δ x i + Δ x i)) =
      effectiveSpreadStart ξ θ Δ x i := by
  obtain ⟨_, _, _, hle, hex⟩ := edgeState_invariants ξ θ Δ x k
  set i := siteFireCount ξ θ Δ x k
  rcases eq_or_ne i 0 with hi | hi
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ (le_effectiveSpreadStart_self ξ θ Δ x i)
      obtain ⟨r, hri, hreq⟩ := hex (Nat.pos_of_ne_zero hi)
      rw [hreq]
      exact le_effectiveSpreadStart_of_lt hri
    · rw [effectiveSpreadStart_le_iff]
      exact ⟨le_max_right _ _, fun r hr ↦ (hle r hr).trans (le_max_left _ _)⟩

/-- Exact step characterization of propagation from site `x` to `x + 1` in terms of
`siteFireCount`, `siteFireTime`, and `treeAppearanceTime`. -/
theorem fireReaches_succ_iff (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    fireReaches ξ θ Δ (x + 1) k ↔
      fireReaches ξ θ Δ x k ∧
        let i := siteFireCount ξ θ Δ x k
        let j := siteFireCount ξ θ Δ (x + 1) k
        ((θ x i = 0 ∧
            (∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r < siteFireTime ξ θ Δ x i + Δ x i) ∧
            treeAppearanceTime ξ θ Δ (x + 1) j ≤ siteFireTime ξ θ Δ x i + Δ x i) ∨
          (0 < θ x i ∧
            (∀ r < i,
              siteFireTime ξ θ Δ x r + Δ x r + θ x r < siteFireTime ξ θ Δ x i + Δ x i + θ x i) ∧
            treeAppearanceTime ξ θ Δ (x + 1) j < siteFireTime ξ θ Δ x i + Δ x i + θ x i)) := by
  by_cases hrk : fireReaches ξ θ Δ x k
  · obtain ⟨hsrc, hdst, hburn, _, _⟩ := edgeState_invariants ξ θ Δ x k
    have ht : (siteStream ξ θ Δ x k).2 = siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) :=
      fireArrivalTime_eq_siteFireTime hrk
    have hrk_bool : (siteStream ξ θ Δ x k).1 = true := hrk
    have hs := edge_s_eq_effectiveSpreadStart ξ θ Δ x k
    have hbar := barrier_lt_iff ξ θ Δ x k (siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) +
      Δ x (siteFireCount ξ θ Δ x k))
    have hed_iff : edgeProp ξ θ Δ x (edgeState ξ θ Δ x (siteStream ξ θ Δ x) k)
          (siteStream ξ θ Δ x k).2 ↔
        ((θ x (siteFireCount ξ θ Δ x k) = 0 ∧
            (∀ r < siteFireCount ξ θ Δ x k,
              siteFireTime ξ θ Δ x r + Δ x r + θ x r <
                siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) +
                  Δ x (siteFireCount ξ θ Δ x k)) ∧
            treeAppearanceTime ξ θ Δ (x + 1) (siteFireCount ξ θ Δ (x + 1) k) ≤
              siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) +
                Δ x (siteFireCount ξ θ Δ x k)) ∨
          (0 < θ x (siteFireCount ξ θ Δ x k) ∧
            (∀ r < siteFireCount ξ θ Δ x k,
              siteFireTime ξ θ Δ x r + Δ x r + θ x r <
                siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) +
                  Δ x (siteFireCount ξ θ Δ x k) + θ x (siteFireCount ξ θ Δ x k)) ∧
            treeAppearanceTime ξ θ Δ (x + 1) (siteFireCount ξ θ Δ (x + 1) k) <
              siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) +
                Δ x (siteFireCount ξ θ Δ x k) + θ x (siteFireCount ξ θ Δ x k))) := by
      dsimp only [edgeProp]
      rw [hsrc, hdst, ht, hburn, hs, hbar, effectiveSpreadStart_lt_iff]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨hθpos, ⟨_, hall⟩, hτ⟩
        exact ⟨hθpos, hall, hτ⟩
      · rintro ⟨hθpos, hall, hτ⟩
        exact ⟨hθpos, ⟨by linarith, hall⟩, hτ⟩
    simp only [hrk, true_and]
    by_cases hp : edgeProp ξ θ Δ x (edgeState ξ θ Δ x (siteStream ξ θ Δ x) k)
        (siteStream ξ θ Δ x k).2
    · have hr1 : fireReaches ξ θ Δ (x + 1) k := by
        dsimp only [fireReaches, siteStream]
        rw [hrk_bool, edgeStep_of_true_pos hp]
      simpa only [hr1, true_iff] using hed_iff.mp hp
    · have hnr1 : ¬ fireReaches ξ θ Δ (x + 1) k := by
        dsimp only [fireReaches, siteStream]
        rw [hrk_bool, edgeStep_of_true_neg hp]
        exact Bool.false_ne_true
      simp only [hnr1, false_iff]
      exact fun h ↦ hp (hed_iff.mpr h)
  · exact ⟨fun h ↦ False.elim (hrk (fireReaches_of_succ h)), fun h ↦ False.elim (hrk h.1)⟩

/-- When origin fire `k` propagates to `x + 1`, its arrival time at `x + 1` is the maximum of the
target tree appearance time and `effectiveSpreadStart`. -/
theorem fireArrivalTime_succ_of_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (h : fireReaches ξ θ Δ (x + 1) k) :
    fireArrivalTime ξ θ Δ (x + 1) k =
      max (treeAppearanceTime ξ θ Δ (x + 1) (siteFireCount ξ θ Δ (x + 1) k))
        (effectiveSpreadStart ξ θ Δ x (siteFireCount ξ θ Δ x k)) := by
  have hrk : fireReaches ξ θ Δ x k := fireReaches_of_succ h
  obtain ⟨hsrc, hdst, hburn, _, _⟩ := edgeState_invariants ξ θ Δ x k
  have ht : (siteStream ξ θ Δ x k).2 = siteFireTime ξ θ Δ x (siteFireCount ξ θ Δ x k) :=
    fireArrivalTime_eq_siteFireTime hrk
  have hrk_bool : (siteStream ξ θ Δ x k).1 = true := hrk
  have hs := edge_s_eq_effectiveSpreadStart ξ θ Δ x k
  by_cases hp : edgeProp ξ θ Δ x (edgeState ξ θ Δ x (siteStream ξ θ Δ x) k)
      (siteStream ξ θ Δ x k).2
  · dsimp only [fireArrivalTime, siteStream]
    rw [hrk_bool, edgeStep_of_true_pos hp]
    dsimp only
    rw [hsrc, hdst, ht, hburn, hs]
  · exfalso
    dsimp only [fireReaches, siteStream] at h
    rw [hrk_bool, edgeStep_of_true_neg hp] at h
    exact Bool.false_ne_true h

/-- Whenever an `(i + 1)`-st fire reaches site `x`, the corresponding tree appeared on or before
`siteFireTime ξ θ Δ x i`. -/
theorem treeAppearanceTime_le_siteFireTime {ξ θ Δ : ℕ → ℕ → ℝ} {x i : ℕ}
    (hex : ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) :
    treeAppearanceTime ξ θ Δ x i ≤ siteFireTime ξ θ Δ x i := by
  cases x with
  | zero =>
    cases i with
    | zero => simp
    | succ j => simp
  | succ x =>
    obtain ⟨k, hc, hr⟩ := hex
    rw [siteFireTime_eq_fireArrivalTime hc hr, fireArrivalTime_succ_of_fireReaches hr, hc]
    exact le_max_left _ _

/-- If `0 < ξ x (j + 1)`, the `(j + 1)`-st burning interval at site `x` ends strictly before the
`(j + 2)`-nd tree appears at site `x`. -/
theorem siteFireTime_add_lt_treeAppearanceTime_succ {ξ θ Δ : ℕ → ℕ → ℝ} {x j : ℕ}
    (hξ : 0 < ξ x (j + 1)) :
    siteFireTime ξ θ Δ x j + θ x j < treeAppearanceTime ξ θ Δ x (j + 1) := by
  rw [treeAppearanceTime_succ]
  linarith

/-- If at least `j + 2` fires reach site `x` and `0 < ξ x (j + 1)`, then the `(j + 1)`-st burning
interval at `x` ends strictly before the `(j + 2)`-nd fire arrives at `x`. -/
theorem siteFireTime_add_lt_siteFireTime_succ {ξ θ Δ : ℕ → ℕ → ℝ} {x j : ℕ}
    (hξ : 0 < ξ x (j + 1))
    (hex : ∃ k, siteFireCount ξ θ Δ x k = j + 1 ∧ fireReaches ξ θ Δ x k) :
    siteFireTime ξ θ Δ x j + θ x j < siteFireTime ξ θ Δ x (j + 1) :=
  (siteFireTime_add_lt_treeAppearanceTime_succ hξ).trans_le (treeAppearanceTime_le_siteFireTime hex)

private lemma siteFireTime_lt_of_lt_of_exists {ξ θ Δ : ℕ → ℕ → ℝ} {x i₁ i₂ : ℕ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i) (hlt : i₁ < i₂)
    (hex : ∃ k, siteFireCount ξ θ Δ x k = i₂ ∧ fireReaches ξ θ Δ x k) :
    siteFireTime ξ θ Δ x i₁ < siteFireTime ξ θ Δ x i₂ := by
  obtain ⟨k₂, hc₂, hr₂⟩ := hex
  induction i₂, hlt using Nat.le_induction generalizing k₂ with
  | base =>
    have hsep := siteFireTime_add_lt_siteFireTime_succ (hξ (i₁ + 1)) ⟨k₂, hc₂, hr₂⟩
    linarith [hθ i₁]
  | succ m hm ih =>
    have hm_lt : m < siteFireCount ξ θ Δ x k₂ := by omega
    obtain ⟨km, _, hcm, hrm⟩ := exists_lt_siteFireCount_eq hm_lt
    have h1 := ih km hcm hrm
    have h2 := siteFireTime_add_lt_siteFireTime_succ (hξ (m + 1)) ⟨k₂, hc₂, hr₂⟩
    linarith [hθ m]

/-- Chronological arrival: if `k₁ < k₂` both reach site `x` under `0 < ξ x` and `0 ≤ θ x`, then
both `siteFireCount` and `fireArrivalTime` are strictly smaller at `k₁` than at `k₂`. -/
theorem fireArrivalTime_lt_of_lt {ξ θ Δ : ℕ → ℕ → ℝ} {x k₁ k₂ : ℕ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i) (hlt : k₁ < k₂)
    (h₁ : fireReaches ξ θ Δ x k₁) (h₂ : fireReaches ξ θ Δ x k₂) :
    siteFireCount ξ θ Δ x k₁ < siteFireCount ξ θ Δ x k₂ ∧
      fireArrivalTime ξ θ Δ x k₁ < fireArrivalTime ξ θ Δ x k₂ := by
  have hcnt := siteFireCount_lt_of_lt hlt h₁
  refine ⟨hcnt, ?_⟩
  rw [fireArrivalTime_eq_siteFireTime h₁, fireArrivalTime_eq_siteFireTime h₂]
  exact siteFireTime_lt_of_lt_of_exists hξ hθ hcnt ⟨k₂, rfl, h₂⟩

private lemma arrow_tail_mem_Icc {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hr : fireReaches ξ θ Δ (x + 1) k) :
    let i := siteFireCount ξ θ Δ x k
    fireArrivalTime ξ θ Δ (x + 1) k - Δ x i ∈
      Set.Icc (siteFireTime ξ θ Δ x i) (siteFireTime ξ θ Δ x i + θ x i) := by
  set i := siteFireCount ξ θ Δ x k
  have harr := fireArrivalTime_succ_of_fireReaches hr
  have hlow : siteFireTime ξ θ Δ x i + Δ x i ≤ fireArrivalTime ξ θ Δ (x + 1) k := by
    rw [harr]
    exact (le_effectiveSpreadStart_self ξ θ Δ x i).trans (le_max_right _ _)
  have hhigh : fireArrivalTime ξ θ Δ (x + 1) k ≤ siteFireTime ξ θ Δ x i + Δ x i + θ x i := by
    rw [harr]
    obtain ⟨_, hcases⟩ := (fireReaches_succ_iff ξ θ Δ x k).mp hr
    rcases hcases with ⟨hθ0, hall, hτ⟩ | ⟨hθpos, hall, hτ⟩
    · refine max_le (by linarith) (effectiveSpreadStart_le_iff.mpr ⟨by linarith, fun r hri ↦ ?_⟩)
      linarith [hall r hri]
    · refine max_le hτ.le (effectiveSpreadStart_le_iff.mpr ⟨by linarith, fun r hri ↦ ?_⟩)
      exact (hall r hri).le
  exact ⟨by linarith, by linarith⟩

/-- **Non-crossing of graphical propagation arrows**: if `k₁ < k₂` both propagate to site `x + 1`
under `0 < ξ` and `0 ≤ θ`, then their arrow tails `u₁ = r₁ - Δ x i₁`, `u₂ = r₂ - Δ x i₂` lie in
the respective burning intervals at site `x`, satisfy `u₁ < u₂` and `r₁ < r₂`, and every
interpolated horizontal coordinate `(1 - lam) * u₁ + lam * r₁` (`lam ∈ [0, 1]`) lies strictly below
`(1 - lam) * u₂ + lam * r₂`. -/
theorem arrow_noncrossing_of_lt {ξ θ Δ : ℕ → ℕ → ℝ} {x k₁ k₂ : ℕ}
    (hξ : ∀ y i, 0 < ξ y i) (hθ : ∀ y i, 0 ≤ θ y i) (hlt : k₁ < k₂)
    (h₁ : fireReaches ξ θ Δ (x + 1) k₁) (h₂ : fireReaches ξ θ Δ (x + 1) k₂) :
    let i₁ := siteFireCount ξ θ Δ x k₁
    let i₂ := siteFireCount ξ θ Δ x k₂
    let r₁ := fireArrivalTime ξ θ Δ (x + 1) k₁
    let r₂ := fireArrivalTime ξ θ Δ (x + 1) k₂
    let u₁ := r₁ - Δ x i₁
    let u₂ := r₂ - Δ x i₂
    u₁ ∈ Set.Icc (siteFireTime ξ θ Δ x i₁) (siteFireTime ξ θ Δ x i₁ + θ x i₁) ∧
      u₂ ∈ Set.Icc (siteFireTime ξ θ Δ x i₂) (siteFireTime ξ θ Δ x i₂ + θ x i₂) ∧
      u₁ < u₂ ∧ r₁ < r₂ ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, (1 - lam) * u₁ + lam * r₁ < (1 - lam) * u₂ + lam * r₂ := by
  have hu₁ := arrow_tail_mem_Icc h₁
  have hu₂ := arrow_tail_mem_Icc h₂
  have hr_lt := (fireArrivalTime_lt_of_lt (hξ (x + 1)) (hθ (x + 1)) hlt h₁ h₂).2
  have hx₁ : fireReaches ξ θ Δ x k₁ := fireReaches_of_succ h₁
  have hx₂ : fireReaches ξ θ Δ x k₂ := fireReaches_of_succ h₂
  have hi_lt : siteFireCount ξ θ Δ x k₁ < siteFireCount ξ θ Δ x k₂ :=
    siteFireCount_lt_of_lt hlt hx₁
  set i₁ := siteFireCount ξ θ Δ x k₁
  set i₂ := siteFireCount ξ θ Δ x k₂
  have hex_succ : ∃ k, siteFireCount ξ θ Δ x k = i₁ + 1 ∧ fireReaches ξ θ Δ x k := by
    rcases Nat.lt_iff_add_one_le.mp hi_lt with hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · exact ⟨k₂, heq.symm, hx₂⟩
    · obtain ⟨m, _, hcm, hrm⟩ := exists_lt_siteFireCount_eq hlt'
      exact ⟨m, hcm, hrm⟩
  have hsep : siteFireTime ξ θ Δ x i₁ + θ x i₁ < siteFireTime ξ θ Δ x (i₁ + 1) :=
    siteFireTime_add_lt_siteFireTime_succ (hξ x (i₁ + 1)) hex_succ
  have hmono_i : siteFireTime ξ θ Δ x (i₁ + 1) ≤ siteFireTime ξ θ Δ x i₂ := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_lt) with heq | hlt'
    · exact heq ▸ le_rfl
    · exact (siteFireTime_lt_of_lt_of_exists (hξ x) (hθ x) hlt' ⟨k₂, rfl, hx₂⟩).le
  have hu_lt : fireArrivalTime ξ θ Δ (x + 1) k₁ - Δ x i₁ <
      fireArrivalTime ξ θ Δ (x + 1) k₂ - Δ x i₂ := by
    linarith [hu₁.2, hu₂.1]
  refine ⟨hu₁, hu₂, hu_lt, hr_lt, fun lam hlam ↦ ?_⟩
  rcases hlam with ⟨hlam0, hlam1⟩
  have h1_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hdiff1 : 0 < (fireArrivalTime ξ θ Δ (x + 1) k₂ - Δ x i₂) -
      (fireArrivalTime ξ θ Δ (x + 1) k₁ - Δ x i₁) := sub_pos.mpr hu_lt
  have hdiff2 : 0 < fireArrivalTime ξ θ Δ (x + 1) k₂ - fireArrivalTime ξ θ Δ (x + 1) k₁ :=
    sub_pos.mpr hr_lt
  have hcombo : 0 < (1 - lam) * ((fireArrivalTime ξ θ Δ (x + 1) k₂ - Δ x i₂) -
      (fireArrivalTime ξ θ Δ (x + 1) k₁ - Δ x i₁)) +
      lam * (fireArrivalTime ξ θ Δ (x + 1) k₂ - fireArrivalTime ξ θ Δ (x + 1) k₁) := by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · simpa using hdiff1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1_nonneg hdiff1.le) (mul_pos hlam_pos hdiff2)
  linarith [hcombo]

end Propagation

/-! ### 3. Pathwise Infinite Site-Burn Theorem and Regime Characterizations -/

section UnboundedAndRegimes

/-- Whenever an `(i + 1)`-st fire reaches site `x` and `0 ≤ θ x`, the partial sum of the first
`i + 1` regrowth times at site `x` bounds `siteFireTime ξ θ Δ x i` from below. -/
theorem sum_range_le_siteFireTime {ξ θ Δ : ℕ → ℕ → ℝ} {x i : ℕ} (hθ : ∀ j, 0 ≤ θ x j)
    (hex : ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) :
    ∑ j ∈ Finset.range (i + 1), ξ x j ≤ siteFireTime ξ θ Δ x i := by
  induction i with
  | zero =>
    simpa using treeAppearanceTime_le_siteFireTime hex
  | succ m ih =>
    obtain ⟨k, hc, hr⟩ := hex
    have hm_lt : m < siteFireCount ξ θ Δ x k := hc ▸ Nat.lt_succ_self m
    obtain ⟨km, _, hcm, hrm⟩ := exists_lt_siteFireCount_eq hm_lt
    have hprev := ih ⟨km, hcm, hrm⟩
    have hcur := treeAppearanceTime_le_siteFireTime ⟨k, hc, hr⟩
    rw [Finset.sum_range_succ]
    rw [treeAppearanceTime_succ] at hcur
    linarith [hθ m]

/-- **Pathwise infinite site-burn theorem**: if all regrowth times are positive, all burning
durations and spreading delays are nonnegative, and partial sums of regrowth times diverge to `∞`
at every site, then every site burns infinitely often at a positive, strictly increasing sequence
of times diverging to `∞`. -/
theorem exists_fireReaches_and_strictMono_and_tendsto_siteFireTime {ξ θ Δ : ℕ → ℕ → ℝ}
    (hξ : ∀ x i, 0 < ξ x i) (hθ : ∀ x i, 0 ≤ θ x i) (hΔ : ∀ x i, 0 ≤ Δ x i)
    (hdiv : ∀ x, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ξ x i) atTop atTop) (x : ℕ) :
    (∀ i : ℕ, ∃ k : ℕ, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) ∧
      StrictMono (siteFireTime ξ θ Δ x) ∧
      0 < siteFireTime ξ θ Δ x 0 ∧
      Tendsto (siteFireTime ξ θ Δ x) atTop atTop := by
  induction x with
  | zero =>
    refine ⟨fun i ↦ ⟨i, siteFireCount_zero_left ξ θ Δ i, fireReaches_zero ξ θ Δ i⟩, ?_, ?_, ?_⟩
    · intro a b hab
      simpa only [siteFireTime_zero_left] using strictMono_originFireTime (hξ 0) (hθ 0) hab
    · simpa only [siteFireTime_zero_left] using originFireTime_pos (hξ 0) (hθ 0) 0
    · have ht0 := tendsto_originFireTime_atTop (hdiv 0) (hθ 0)
      refine ht0.congr fun k ↦ ?_
      exact (siteFireTime_zero_left ξ θ Δ k).symm
  | succ x ih =>
    rcases ih with ⟨hex_x, _, _, htend_x⟩
    have hex_succ : ∀ j : ℕ, ∃ k : ℕ,
        siteFireCount ξ θ Δ (x + 1) k = j ∧ fireReaches ξ θ Δ (x + 1) k := by
      intro j
      induction j with
      | zero =>
        by_contra! hnone
        have hcnt0 : ∀ k, siteFireCount ξ θ Δ (x + 1) k = 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [siteFireCount_succ_of_not_fireReaches (hnone k ihk), ihk]
        set τ := treeAppearanceTime ξ θ Δ (x + 1) 0
        obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend_x (τ + 1)).exists
        have hex_gt : ∃ i, τ < siteFireTime ξ θ Δ x i + Δ x i + θ x i :=
          ⟨N, by linarith [hΔ x N, hθ x N]⟩
        classical
        let i := Nat.find hex_gt
        have hi_gt : τ < siteFireTime ξ θ Δ x i + Δ x i + θ x i := Nat.find_spec hex_gt
        have hi_min : ∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤ τ :=
          fun r hr ↦ not_lt.mp (Nat.find_min hex_gt hr)
        obtain ⟨k, hck, hrk⟩ := hex_x i
        refine hnone k (hcnt0 k) ((fireReaches_succ_iff ξ θ Δ x k).mpr ⟨hrk, ?_⟩)
        rw [hck, hcnt0 k]
        rcases eq_or_lt_of_le (hθ x i) with hθ0 | hθpos
        · refine Or.inl ⟨hθ0.symm, fun r hri ↦ ?_, by linarith⟩
          linarith [hi_min r hri]
        · exact Or.inr ⟨hθpos, fun r hri ↦ (hi_min r hri).trans_lt hi_gt, hi_gt⟩
      | succ j ihj =>
        obtain ⟨k₀, hck₀, hrk₀⟩ := ihj
        by_contra! hnone
        have hcnt_const : ∀ k ≥ k₀ + 1, siteFireCount ξ θ Δ (x + 1) k = j + 1 := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rw [siteFireCount_succ_of_fireReaches hrk₀, hck₀]
          | succ m _ ihm =>
            rw [siteFireCount_succ_of_not_fireReaches (hnone m ihm), ihm]
        set i₀ := siteFireCount ξ θ Δ x (k₀ + 1)
        set τ := treeAppearanceTime ξ θ Δ (x + 1) (j + 1)
        set B := max τ ((edgeState ξ θ Δ x (siteStream ξ θ Δ x) (k₀ + 1)).barrier)
        have h_ev := htend_x.eventually (eventually_gt_atTop B)
        obtain ⟨i₁, hi₁_gt, hi₁_ge⟩ := (h_ev.and (eventually_ge_atTop i₀)).exists
        have hex_gt : ∃ m, B < siteFireTime ξ θ Δ x (i₀ + m) + Δ x (i₀ + m) + θ x (i₀ + m) := by
          refine ⟨i₁ - i₀, ?_⟩
          have heq : i₀ + (i₁ - i₀) = i₁ := Nat.add_sub_of_le hi₁_ge
          rw [heq]
          linarith [hΔ x i₁, hθ x i₁]
        classical
        let m := Nat.find hex_gt
        set i := i₀ + m
        have hi_gt : B < siteFireTime ξ θ Δ x i + Δ x i + θ x i := Nat.find_spec hex_gt
        have hi_min : ∀ r < i, siteFireTime ξ θ Δ x r + Δ x r + θ x r ≤ B := by
          intro r hr
          by_cases hri₀ : r < i₀
          · obtain ⟨_, _, _, hbar_le, _⟩ := edgeState_invariants ξ θ Δ x (k₀ + 1)
            exact (hbar_le r hri₀).trans (le_max_right _ _)
          · have hrm : r - i₀ < m := by omega
            have heq : i₀ + (r - i₀) = r := Nat.add_sub_of_le (not_lt.mp hri₀)
            have hle := not_lt.mp (Nat.find_min hex_gt hrm)
            rwa [heq] at hle
        obtain ⟨k, hck, hrk⟩ := hex_x i
        have hk_ge : k₀ + 1 ≤ k := by
          by_contra hlt
          have hlt' : k < k₀ + 1 := Nat.lt_of_not_ge hlt
          have := siteFireCount_lt_of_lt hlt' hrk
          omega
        have hτ_le : τ ≤ B := le_max_left _ _
        refine hnone k (hcnt_const k hk_ge) ((fireReaches_succ_iff ξ θ Δ x k).mpr ⟨hrk, ?_⟩)
        rw [hck, hcnt_const k hk_ge]
        rcases eq_or_lt_of_le (hθ x i) with hθ0 | hθpos
        · refine Or.inl ⟨hθ0.symm, fun r hri ↦ ?_, by linarith⟩
          linarith [hi_min r hri]
        · exact Or.inr ⟨hθpos, fun r hri ↦ (hi_min r hri).trans_lt hi_gt, hτ_le.trans_lt hi_gt⟩
    refine ⟨hex_succ, ?_, ?_, ?_⟩
    · exact strictMono_nat_of_lt_succ fun j ↦ by
        have hsep := siteFireTime_add_lt_siteFireTime_succ (hξ (x + 1) (j + 1)) (hex_succ (j + 1))
        linarith [hθ (x + 1) j]
    · exact (hξ (x + 1) 0).trans_le (treeAppearanceTime_le_siteFireTime (hex_succ 0))
    · exact tendsto_atTop_mono (fun j ↦ sum_range_le_siteFireTime (hθ (x + 1)) (hex_succ j))
        ((hdiv (x + 1)).comp (tendsto_add_atTop_nat 1))

/-- If no prior fire reached site `x` before `k`, then no prior fire reached `x + 1` before `k`. -/
theorem siteFireCount_succ_eq_zero_of_eq_zero {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hc : siteFireCount ξ θ Δ x k = 0) : siteFireCount ξ θ Δ (x + 1) k = 0 :=
  Nat.eq_zero_of_le_zero ((siteFireCount_succ_le ξ θ Δ x k).trans hc.le)

/-- First-fire propagation criterion across edge `x → x + 1`: when `k` is the first fire to reach
`x`, propagation to `x + 1` depends only on `θ x 0`, `Δ x 0`, `siteFireTime ξ θ Δ x 0`, and
`ξ (x + 1) 0`. -/
theorem fireReaches_succ_iff_of_siteFireCount_eq_zero {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hc : siteFireCount ξ θ Δ x k = 0) (hr : fireReaches ξ θ Δ x k) :
    fireReaches ξ θ Δ (x + 1) k ↔
      (θ x 0 = 0 ∧ ξ (x + 1) 0 ≤ siteFireTime ξ θ Δ x 0 + Δ x 0) ∨
        (0 < θ x 0 ∧ ξ (x + 1) 0 < siteFireTime ξ θ Δ x 0 + Δ x 0 + θ x 0) := by
  have hc1 := siteFireCount_succ_eq_zero_of_eq_zero hc
  rw [fireReaches_succ_iff, hc, hc1]
  simp [hr]

/-- When the first fire `k` at site `x` propagates to `x + 1`, both `fireArrivalTime` at
`(x + 1, k)` and `siteFireTime ξ θ Δ (x + 1) 0` equal
`max (ξ (x + 1) 0) (siteFireTime ξ θ Δ x 0 + Δ x 0)`. -/
theorem fireArrivalTime_succ_of_siteFireCount_eq_zero {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hc : siteFireCount ξ θ Δ x k = 0) (hr1 : fireReaches ξ θ Δ (x + 1) k) :
    fireArrivalTime ξ θ Δ (x + 1) k = max (ξ (x + 1) 0) (siteFireTime ξ θ Δ x 0 + Δ x 0) ∧
      siteFireTime ξ θ Δ (x + 1) 0 = fireArrivalTime ξ θ Δ (x + 1) k := by
  have hc1 := siteFireCount_succ_eq_zero_of_eq_zero hc
  refine ⟨?_, siteFireTime_eq_fireArrivalTime hc1 hr1⟩
  rw [fireArrivalTime_succ_of_fireReaches hr1, hc, hc1, treeAppearanceTime_zero,
    effectiveSpreadStart_zero]

/-- Instant-burning (`θ = 0`) first-fire propagation across edge `x → x + 1`. -/
theorem fireReaches_succ_zero_theta_iff_of_siteFireCount_eq_zero {ξ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hc : siteFireCount ξ 0 Δ x k = 0) (hr : fireReaches ξ 0 Δ x k) :
    fireReaches ξ 0 Δ (x + 1) k ↔ ξ (x + 1) 0 ≤ fireArrivalTime ξ 0 Δ x k + Δ x 0 := by
  rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hc hr, fireArrivalTime_eq_siteFireTime hr, hc]
  simp

/-- Instant-burning (`θ = 0`) general propagation step across edge `x → x + 1`. -/
theorem fireReaches_succ_zero_theta_iff {ξ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hr : fireReaches ξ 0 Δ x k) :
    let i := siteFireCount ξ 0 Δ x k
    let j := siteFireCount ξ 0 Δ (x + 1) k
    fireReaches ξ 0 Δ (x + 1) k ↔
      (∀ r < i, siteFireTime ξ 0 Δ x r + Δ x r < siteFireTime ξ 0 Δ x i + Δ x i) ∧
        treeAppearanceTime ξ 0 Δ (x + 1) j ≤ siteFireTime ξ 0 Δ x i + Δ x i := by
  rw [fireReaches_succ_iff]
  simp [hr]

/-- Under instant burning (`θ = 0`), whenever origin fire `k` propagates from `x` to `x + 1`, its
arrival time at `x + 1` is `siteFireTime ξ 0 Δ x i + Δ x i`. -/
theorem fireArrivalTime_succ_zero_theta {ξ Δ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hr1 : fireReaches ξ 0 Δ (x + 1) k) :
    fireArrivalTime ξ 0 Δ (x + 1) k =
      siteFireTime ξ 0 Δ x (siteFireCount ξ 0 Δ x k) + Δ x (siteFireCount ξ 0 Δ x k) := by
  have hr : fireReaches ξ 0 Δ x k := fireReaches_of_succ hr1
  obtain ⟨hall, hτ⟩ := (fireReaches_succ_zero_theta_iff hr).mp hr1
  rw [fireArrivalTime_succ_of_fireReaches hr1]
  have hs : effectiveSpreadStart ξ 0 Δ x (siteFireCount ξ 0 Δ x k) =
      siteFireTime ξ 0 Δ x (siteFireCount ξ 0 Δ x k) + Δ x (siteFireCount ξ 0 Δ x k) := by
    refine le_antisymm (effectiveSpreadStart_le_iff.mpr ⟨le_rfl, fun r hri ↦ ?_⟩)
      (le_effectiveSpreadStart_self ξ 0 Δ x (siteFireCount ξ 0 Δ x k))
    simpa using (hall r hri).le
  rw [hs, max_eq_right hτ]

/-- **Prefix invariance before fire `k` under `θ = 0`**: if `Δ₁` and `Δ₂` agree on `(x, r)` for all
`x < n` and `r < siteFireCount ξ 0 Δ₁ x k`, then for every `x ≤ n` and `r < k`, `fireReaches` and
`fireArrivalTime` coincide at `(x, r)` and `siteFireCount ξ 0 Δ₁ x k = siteFireCount ξ 0 Δ₂ x k`. -/
theorem fireReaches_and_arrival_congr_lt_of_theta_zero {ξ Δ₁ Δ₂ : ℕ → ℕ → ℝ} {n k : ℕ}
    (h_eq : ∀ x < n, ∀ r < siteFireCount ξ 0 Δ₁ x k, Δ₁ x r = Δ₂ x r) :
    (∀ x ≤ n, ∀ r < k,
      (fireReaches ξ 0 Δ₁ x r ↔ fireReaches ξ 0 Δ₂ x r) ∧
        fireArrivalTime ξ 0 Δ₁ x r = fireArrivalTime ξ 0 Δ₂ x r) ∧
      ∀ x ≤ n, siteFireCount ξ 0 Δ₁ x k = siteFireCount ξ 0 Δ₂ x k := by
  have hmain : ∀ x ≤ n,
      (∀ r < k, (fireReaches ξ 0 Δ₁ x r ↔ fireReaches ξ 0 Δ₂ x r) ∧
        fireArrivalTime ξ 0 Δ₁ x r = fireArrivalTime ξ 0 Δ₂ x r) ∧
      siteFireCount ξ 0 Δ₁ x k = siteFireCount ξ 0 Δ₂ x k := by
    intro x hxn
    induction x with
    | zero => simp
    | succ x ih =>
      have hlt_n : x < n := Nat.lt_of_succ_le hxn
      obtain ⟨ih_r, _⟩ := ih hlt_n.le
      have hcnt_x : ∀ m ≤ k, siteFireCount ξ 0 Δ₁ x m = siteFireCount ξ 0 Δ₂ x m := by
        intro m hm
        classical
        simp only [siteFireCount_def]
        congr 1
        refine Finset.filter_congr fun r hr ↦ ?_
        exact (ih_r r (lt_of_lt_of_le (Finset.mem_range.mp hr) hm)).1
      have hsft_x : ∀ i < siteFireCount ξ 0 Δ₁ x k,
          siteFireTime ξ 0 Δ₁ x i = siteFireTime ξ 0 Δ₂ x i := by
        intro i hi
        obtain ⟨m, hmk, hcm, hrm⟩ := exists_lt_siteFireCount_eq hi
        have hrm₂ : fireReaches ξ 0 Δ₂ x m := (ih_r m hmk).1.mp hrm
        have hcm₂ : siteFireCount ξ 0 Δ₂ x m = i := (hcnt_x m hmk.le).symm.trans hcm
        rw [siteFireTime_eq_fireArrivalTime hcm hrm, siteFireTime_eq_fireArrivalTime hcm₂ hrm₂,
          (ih_r m hmk).2]
      have hstep : ∀ m ≤ k, ∀ r < m,
          (fireReaches ξ 0 Δ₁ (x + 1) r ↔ fireReaches ξ 0 Δ₂ (x + 1) r) ∧
            fireArrivalTime ξ 0 Δ₁ (x + 1) r = fireArrivalTime ξ 0 Δ₂ (x + 1) r := by
        intro m hm
        induction m with
        | zero => intro r hr; omega
        | succ m ihm =>
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact ihm (Nat.le_of_succ_le hm) r hlt
          · have hrk : r < k := hm
            have hcnt_dst : siteFireCount ξ 0 Δ₁ (x + 1) r = siteFireCount ξ 0 Δ₂ (x + 1) r := by
              classical
              simp only [siteFireCount_def]
              congr 1
              exact Finset.filter_congr fun q hq ↦
                (ihm (Nat.le_of_succ_le hm) q (Finset.mem_range.mp hq)).1
            have htree_eq : treeAppearanceTime ξ 0 Δ₁ (x + 1) (siteFireCount ξ 0 Δ₁ (x + 1) r) =
                treeAppearanceTime ξ 0 Δ₂ (x + 1) (siteFireCount ξ 0 Δ₂ (x + 1) r) := by
              rw [← hcnt_dst]
              cases h_j : siteFireCount ξ 0 Δ₁ (x + 1) r with
              | zero => simp
              | succ j =>
                simp only [treeAppearanceTime_succ]
                have hj_lt : j < siteFireCount ξ 0 Δ₁ (x + 1) r := h_j ▸ Nat.lt_succ_self j
                obtain ⟨q, hqr, hcq, hrq⟩ := exists_lt_siteFireCount_eq hj_lt
                have hq_step := ihm (Nat.le_of_succ_le hm) q hqr
                have hrq₂ : fireReaches ξ 0 Δ₂ (x + 1) q := hq_step.1.mp hrq
                have hcq₂ : siteFireCount ξ 0 Δ₂ (x + 1) q = j := by
                  have hcnt_q : siteFireCount ξ 0 Δ₁ (x + 1) q =
                      siteFireCount ξ 0 Δ₂ (x + 1) q := by
                    classical
                    simp only [siteFireCount_def]
                    congr 1
                    exact Finset.filter_congr fun p hp ↦
                      (ihm (Nat.le_of_succ_le hm) p ((Finset.mem_range.mp hp).trans hqr)).1
                  exact hcnt_q.symm.trans hcq
                rw [siteFireTime_eq_fireArrivalTime hcq hrq,
                  siteFireTime_eq_fireArrivalTime hcq₂ hrq₂, hq_step.2]
            by_cases hrx₁ : fireReaches ξ 0 Δ₁ x r
            · have hrx₂ : fireReaches ξ 0 Δ₂ x r := (ih_r r hrk).1.mp hrx₁
              have hi_lt : siteFireCount ξ 0 Δ₁ x r < siteFireCount ξ 0 Δ₁ x k :=
                siteFireCount_lt_of_lt hrk hrx₁
              have hci : siteFireCount ξ 0 Δ₁ x r = siteFireCount ξ 0 Δ₂ x r := hcnt_x r hrk.le
              have h_iff : fireReaches ξ 0 Δ₁ (x + 1) r ↔ fireReaches ξ 0 Δ₂ (x + 1) r := by
                have hs1 := fireReaches_succ_zero_theta_iff hrx₁
                have hs2 := fireReaches_succ_zero_theta_iff hrx₂
                dsimp only at hs1 hs2
                rw [hs1, hs2, ← hci, htree_eq, hsft_x _ hi_lt, h_eq x hlt_n _ hi_lt]
                refine and_congr_left' (forall_congr' fun q ↦ imp_congr_right fun hqi ↦ ?_)
                rw [hsft_x q (hqi.trans hi_lt), h_eq x hlt_n q (hqi.trans hi_lt)]
              refine ⟨h_iff, ?_⟩
              by_cases hr1 : fireReaches ξ 0 Δ₁ (x + 1) r
              · have hr2 : fireReaches ξ 0 Δ₂ (x + 1) r := h_iff.mp hr1
                rw [fireArrivalTime_succ_zero_theta hr1, fireArrivalTime_succ_zero_theta hr2,
                  ← hci, hsft_x _ hi_lt, h_eq x hlt_n _ hi_lt]
              · have hr2 : ¬ fireReaches ξ 0 Δ₂ (x + 1) r := fun h ↦ hr1 (h_iff.mpr h)
                rw [fireArrivalTime_eq_zero_of_not_fireReaches hr1,
                  fireArrivalTime_eq_zero_of_not_fireReaches hr2]
            · have hrx₂ : ¬ fireReaches ξ 0 Δ₂ x r := fun h ↦ hrx₁ ((ih_r r hrk).1.mpr h)
              have hnr₁ : ¬ fireReaches ξ 0 Δ₁ (x + 1) r := fun h ↦ hrx₁ (fireReaches_of_succ h)
              have hnr₂ : ¬ fireReaches ξ 0 Δ₂ (x + 1) r := fun h ↦ hrx₂ (fireReaches_of_succ h)
              simp [hnr₁, hnr₂, fireArrivalTime_eq_zero_of_not_fireReaches]
      have hstep_k := hstep k le_rfl
      refine ⟨hstep_k, ?_⟩
      classical
      simp only [siteFireCount_def]
      congr 1
      exact Finset.filter_congr fun r hr ↦ (hstep_k r (Finset.mem_range.mp hr)).1
  exact ⟨fun x hx ↦ (hmain x hx).1, fun x hx ↦ (hmain x hx).2⟩

/-- **Delay monotonicity for fixed origin fire `k` when `θ = 0`**: increasing the spreading delays
`Δ x (siteFireCount ξ 0 Δ₁ x k)` experienced by fire `k` across `x < n` while keeping earlier fires'
delays unchanged preserves propagation to site `n` and monotonically increases the arrival time. -/
theorem fireReaches_and_arrival_mono_of_theta_zero {ξ Δ₁ Δ₂ : ℕ → ℕ → ℝ} {n k : ℕ}
    (h_eq : ∀ x < n, ∀ r < siteFireCount ξ 0 Δ₁ x k, Δ₁ x r = Δ₂ x r)
    (h_le : ∀ x < n, Δ₁ x (siteFireCount ξ 0 Δ₁ x k) ≤ Δ₂ x (siteFireCount ξ 0 Δ₁ x k))
    (hrn : fireReaches ξ 0 Δ₁ n k) :
    fireReaches ξ 0 Δ₂ n k ∧ fireArrivalTime ξ 0 Δ₁ n k ≤ fireArrivalTime ξ 0 Δ₂ n k := by
  obtain ⟨hcongr_lt, hcnt_eq⟩ := fireReaches_and_arrival_congr_lt_of_theta_zero h_eq
  suffices ∀ x ≤ n, fireReaches ξ 0 Δ₂ x k ∧
      fireArrivalTime ξ 0 Δ₁ x k ≤ fireArrivalTime ξ 0 Δ₂ x k from this n le_rfl
  intro x hxn
  induction x with
  | zero => simp
  | succ x ih =>
    have hlt_n : x < n := Nat.lt_of_succ_le hxn
    have hrx₁_succ : fireReaches ξ 0 Δ₁ (x + 1) k := fireReaches_mono_left hxn hrn
    have hrx₁ : fireReaches ξ 0 Δ₁ x k := fireReaches_of_succ hrx₁_succ
    obtain ⟨hrx₂, harr_le⟩ := ih hlt_n.le
    have hci : siteFireCount ξ 0 Δ₁ x k = siteFireCount ξ 0 Δ₂ x k := hcnt_eq x hlt_n.le
    have hcj : siteFireCount ξ 0 Δ₁ (x + 1) k = siteFireCount ξ 0 Δ₂ (x + 1) k :=
      hcnt_eq (x + 1) hxn
    have hsft_lt : ∀ r < siteFireCount ξ 0 Δ₁ x k,
        siteFireTime ξ 0 Δ₁ x r = siteFireTime ξ 0 Δ₂ x r := by
      intro r hr
      obtain ⟨m, hmk, hcm, hrm⟩ := exists_lt_siteFireCount_eq hr
      have hrm₂ : fireReaches ξ 0 Δ₂ x m := (hcongr_lt x hlt_n.le m hmk).1.mp hrm
      have hcm₂ : siteFireCount ξ 0 Δ₂ x m = r := by
        have hm_cnt : siteFireCount ξ 0 Δ₁ x m = siteFireCount ξ 0 Δ₂ x m := by
          classical
          simp only [siteFireCount_def]
          congr 1
          exact Finset.filter_congr fun q hq ↦
            (hcongr_lt x hlt_n.le q ((Finset.mem_range.mp hq).trans hmk)).1
        exact hm_cnt.symm.trans hcm
      rw [siteFireTime_eq_fireArrivalTime hcm hrm, siteFireTime_eq_fireArrivalTime hcm₂ hrm₂,
        (hcongr_lt x hlt_n.le m hmk).2]
    have htree_eq : treeAppearanceTime ξ 0 Δ₁ (x + 1) (siteFireCount ξ 0 Δ₁ (x + 1) k) =
        treeAppearanceTime ξ 0 Δ₂ (x + 1) (siteFireCount ξ 0 Δ₂ (x + 1) k) := by
      rw [← hcj]
      cases h_j : siteFireCount ξ 0 Δ₁ (x + 1) k with
      | zero => simp
      | succ j =>
        simp only [treeAppearanceTime_succ]
        have hj_lt : j < siteFireCount ξ 0 Δ₁ (x + 1) k := h_j ▸ Nat.lt_succ_self j
        obtain ⟨m, hmk, hcm, hrm⟩ := exists_lt_siteFireCount_eq hj_lt
        have hrm₂ : fireReaches ξ 0 Δ₂ (x + 1) m := (hcongr_lt (x + 1) hxn m hmk).1.mp hrm
        have hcm₂ : siteFireCount ξ 0 Δ₂ (x + 1) m = j := by
          have hm_cnt : siteFireCount ξ 0 Δ₁ (x + 1) m = siteFireCount ξ 0 Δ₂ (x + 1) m := by
            classical
            simp only [siteFireCount_def]
            congr 1
            exact Finset.filter_congr fun q hq ↦
              (hcongr_lt (x + 1) hxn q ((Finset.mem_range.mp hq).trans hmk)).1
          exact hm_cnt.symm.trans hcm
        rw [siteFireTime_eq_fireArrivalTime hcm hrm, siteFireTime_eq_fireArrivalTime hcm₂ hrm₂,
          (hcongr_lt (x + 1) hxn m hmk).2]
    have ht_le : siteFireTime ξ 0 Δ₁ x (siteFireCount ξ 0 Δ₁ x k) +
          Δ₁ x (siteFireCount ξ 0 Δ₁ x k) ≤
        siteFireTime ξ 0 Δ₂ x (siteFireCount ξ 0 Δ₂ x k) +
          Δ₂ x (siteFireCount ξ 0 Δ₂ x k) := by
      rw [← fireArrivalTime_eq_siteFireTime hrx₁, ← fireArrivalTime_eq_siteFireTime hrx₂, ← hci]
      linarith [h_le x hlt_n]
    obtain ⟨hall₁, hτ₁⟩ := (fireReaches_succ_zero_theta_iff hrx₁).mp hrx₁_succ
    have hrx₂_succ : fireReaches ξ 0 Δ₂ (x + 1) k := by
      have hs2 := fireReaches_succ_zero_theta_iff hrx₂
      dsimp only at hs2
      rw [hs2]
      refine ⟨fun r hri ↦ ?_, by linarith [htree_eq]⟩
      have hri' : r < siteFireCount ξ 0 Δ₁ x k := hci ▸ hri
      rw [← hsft_lt r hri', ← h_eq x hlt_n r hri']
      exact (hall₁ r hri').trans_le ht_le
    refine ⟨hrx₂_succ, ?_⟩
    rw [fireArrivalTime_succ_zero_theta hrx₁_succ, fireArrivalTime_succ_zero_theta hrx₂_succ]
    exact ht_le

/-- In the instant-burning constant-delay model (`θ = 0`, `Δ = const a`), any origin fire `k` that
reaches site `x` arrives at exact time `originFireTime ξ 0 k + a * x`. -/
theorem fireArrivalTime_const_delay {ξ : ℕ → ℕ → ℝ} {a : ℝ} {x k : ℕ}
    (hr : fireReaches ξ 0 (fun _ _ ↦ a) x k) :
    fireArrivalTime ξ 0 (fun _ _ ↦ a) x k = originFireTime ξ 0 k + a * (x : ℝ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hrx : fireReaches ξ 0 (fun _ _ ↦ a) x k := fireReaches_of_succ hr
    rw [fireArrivalTime_succ_zero_theta hr, ← fireArrivalTime_eq_siteFireTime hrx, ih hrx]
    push_cast
    ring

/-- Under `θ = 0`, `Δ = const a`, and `0 < ξ 0`, propagation from `x` to `x + 1` holds iff `x`
burns and the target tree appears by `originFireTime ξ 0 k + a * (x + 1)`. -/
theorem fireReaches_succ_const_delay_iff {ξ : ℕ → ℕ → ℝ} {a : ℝ} (hξ0 : ∀ j, 0 < ξ 0 j)
    (x k : ℕ) :
    fireReaches ξ 0 (fun _ _ ↦ a) (x + 1) k ↔
      fireReaches ξ 0 (fun _ _ ↦ a) x k ∧
        treeAppearanceTime ξ 0 (fun _ _ ↦ a) (x + 1)
          (siteFireCount ξ 0 (fun _ _ ↦ a) (x + 1) k) ≤
          originFireTime ξ 0 k + a * ((x + 1 : ℕ) : ℝ) := by
  by_cases hr : fireReaches ξ 0 (fun _ _ ↦ a) x k
  · have hstep := fireReaches_succ_zero_theta_iff (ξ := ξ) (Δ := fun _ _ ↦ a) hr
    dsimp only at hstep
    rw [hstep]
    simp only [hr, true_and]
    have ht : siteFireTime ξ 0 (fun _ _ ↦ a) x (siteFireCount ξ 0 (fun _ _ ↦ a) x k) + a =
        originFireTime ξ 0 k + a * ((x + 1 : ℕ) : ℝ) := by
      rw [← fireArrivalTime_eq_siteFireTime hr, fireArrivalTime_const_delay hr]
      push_cast; ring
    rw [ht]
    refine and_iff_right (fun r hri ↦ ?_)
    obtain ⟨m, hmk, hcm, hrm⟩ := exists_lt_siteFireCount_eq hri
    rw [siteFireTime_eq_fireArrivalTime hcm hrm, fireArrivalTime_const_delay hrm]
    have hnu : originFireTime ξ 0 m < originFireTime ξ 0 k :=
      strictMono_originFireTime hξ0 (fun _ ↦ le_rfl) hmk
    push_cast
    linarith
  · exact ⟨fun h ↦ False.elim (hr (fireReaches_of_succ h)), fun h ↦ False.elim (hr h.1)⟩

/-- In the instant-burning constant-delay model (`θ = 0`, `Δ = const a`), the first origin fire
`k = 0` reaches all sites iff `ξ (x + 1) 0 ≤ ξ 0 0 + a * (x + 1)` for every `x : ℕ`. -/
theorem forall_fireReaches_zero_const_delay_iff (ξ : ℕ → ℕ → ℝ) (a : ℝ) :
    (∀ x : ℕ, fireReaches ξ 0 (fun _ _ ↦ a) x 0) ↔
      ∀ x : ℕ, ξ (x + 1) 0 ≤ ξ 0 0 + a * ((x + 1 : ℕ) : ℝ) := by
  have hstep : ∀ n : ℕ, fireReaches ξ 0 (fun _ _ ↦ a) n 0 ↔
      ∀ x < n, ξ (x + 1) 0 ≤ ξ 0 0 + a * ((x + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ x ih =>
      by_cases hr : fireReaches ξ 0 (fun _ _ ↦ a) x 0
      · have hc : siteFireCount ξ 0 (fun _ _ ↦ a) x 0 = 0 := siteFireCount_zero _ _ _ _
        rw [fireReaches_succ_zero_theta_iff_of_siteFireCount_eq_zero hc hr,
          fireArrivalTime_const_delay hr, originFireTime_zero]
        refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · exact ih.mp hr y hlt
          · push_cast at h ⊢; linarith
        · have hx := h x (Nat.lt_succ_self x)
          push_cast at hx ⊢; linarith
      · refine ⟨fun h ↦ False.elim (hr (fireReaches_of_succ h)), fun h ↦ ?_⟩
        exact False.elim (hr (ih.mpr fun y hy ↦ h y (Nat.lt_succ_of_lt hy)))
  exact ⟨fun hall x ↦ (hstep (x + 1)).mp (hall (x + 1)) x (Nat.lt_succ_self x),
    fun hall n ↦ (hstep n).mpr fun x _ ↦ hall x⟩

/-- In the instant-spread model (`Δ = 0`) with `0 < ξ` and `0 ≤ θ`, burning intervals never
overtake: if `i + 1` fires reach site `x`, then `siteFireTime x r + θ x r < siteFireTime x i`
for all `r < i`. -/
theorem siteFireTime_add_theta_lt_of_lt {ξ θ : ℕ → ℕ → ℝ} {x r i : ℕ}
    (hξ : ∀ j, 0 < ξ x j) (hθ : ∀ j, 0 ≤ θ x j) (hr : r < i)
    (hex : ∃ k, siteFireCount ξ θ 0 x k = i ∧ fireReaches ξ θ 0 x k) :
    siteFireTime ξ θ 0 x r + θ x r < siteFireTime ξ θ 0 x i := by
  obtain ⟨k, hc, hrk⟩ := hex
  have hex_succ : ∃ m, siteFireCount ξ θ 0 x m = r + 1 ∧ fireReaches ξ θ 0 x m := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with heq | hlt
    · exact ⟨k, hc.trans heq.symm, hrk⟩
    · obtain ⟨m, _, hcm, hrm⟩ := exists_lt_siteFireCount_eq (hc ▸ hlt)
      exact ⟨m, hcm, hrm⟩
  have hsep := siteFireTime_add_lt_siteFireTime_succ (hξ (r + 1)) hex_succ
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with heq | hlt
  · exact heq ▸ hsep
  · exact hsep.trans (siteFireTime_lt_of_lt_of_exists hξ hθ hlt ⟨k, hc, hrk⟩)

/-- Instant-spread (`Δ = 0`) propagation step across edge `x → x + 1` under `0 < ξ x` and
`0 ≤ θ x`. -/
theorem fireReaches_succ_zero_delta_iff {ξ θ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hξ : ∀ j, 0 < ξ x j) (hθ : ∀ j, 0 ≤ θ x j) (hr : fireReaches ξ θ 0 x k) :
    let i := siteFireCount ξ θ 0 x k
    let j := siteFireCount ξ θ 0 (x + 1) k
    fireReaches ξ θ 0 (x + 1) k ↔
      (θ x i = 0 ∧ treeAppearanceTime ξ θ 0 (x + 1) j ≤ siteFireTime ξ θ 0 x i) ∨
        (0 < θ x i ∧ treeAppearanceTime ξ θ 0 (x + 1) j < siteFireTime ξ θ 0 x i + θ x i) := by
  have hno : ∀ r < siteFireCount ξ θ 0 x k,
      siteFireTime ξ θ 0 x r + θ x r < siteFireTime ξ θ 0 x (siteFireCount ξ θ 0 x k) :=
    fun r hri ↦ siteFireTime_add_theta_lt_of_lt hξ hθ hri ⟨k, rfl, hr⟩
  rw [fireReaches_succ_iff]
  simp only [hr, Pi.zero_apply, add_zero, true_and]
  refine or_congr ⟨fun ⟨h0, _, hτ⟩ ↦ ⟨h0, hτ⟩, fun ⟨h0, hτ⟩ ↦ ⟨h0, hno, hτ⟩⟩
    ⟨fun ⟨hp, _, hτ⟩ ↦ ⟨hp, hτ⟩, fun ⟨hp, hτ⟩ ↦ ⟨hp, fun r hri ↦ ?_, hτ⟩⟩
  linarith [hno r hri]

/-- Under instant spread (`Δ = 0`), `0 < ξ x`, and `0 ≤ θ x`, whenever origin fire `k` propagates
to `x + 1`, its arrival time at `x + 1` equals the max of tree appearance and `siteFireTime`. -/
theorem fireArrivalTime_succ_zero_delta {ξ θ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hξ : ∀ j, 0 < ξ x j) (hθ : ∀ j, 0 ≤ θ x j) (hr1 : fireReaches ξ θ 0 (x + 1) k) :
    fireArrivalTime ξ θ 0 (x + 1) k =
      max (treeAppearanceTime ξ θ 0 (x + 1) (siteFireCount ξ θ 0 (x + 1) k))
        (siteFireTime ξ θ 0 x (siteFireCount ξ θ 0 x k)) := by
  have hr : fireReaches ξ θ 0 x k := fireReaches_of_succ hr1
  rw [fireArrivalTime_succ_of_fireReaches hr1]
  congr 1
  refine le_antisymm (effectiveSpreadStart_le_iff.mpr ⟨by simp, fun r hri ↦ ?_⟩) ?_
  · simpa using (siteFireTime_add_theta_lt_of_lt hξ hθ hri ⟨k, rfl, hr⟩).le
  · simpa using le_effectiveSpreadStart_self ξ θ 0 x (siteFireCount ξ θ 0 x k)

/-- **Spatial monotonicity under instant spread (`Δ = 0`)**: whenever at least `i + 1` fires reach
site `x + 1` (in particular whenever every site burns infinitely often),
`siteFireTime ξ θ 0 x i ≤ siteFireTime ξ θ 0 (x + 1) i` for all `x` and `i`. -/
theorem siteFireTime_le_succ_zero_delta {ξ θ : ℕ → ℕ → ℝ} {x i : ℕ}
    (hξ : ∀ j, 0 < ξ x j) (hθ : ∀ j, 0 ≤ θ x j)
    (hex : ∃ k, siteFireCount ξ θ 0 (x + 1) k = i ∧ fireReaches ξ θ 0 (x + 1) k) :
    siteFireTime ξ θ 0 x i ≤ siteFireTime ξ θ 0 (x + 1) i := by
  obtain ⟨k, hc, hr1⟩ := hex
  have hr : fireReaches ξ θ 0 x k := fireReaches_of_succ hr1
  have hi_le : i ≤ siteFireCount ξ θ 0 x k := hc ▸ siteFireCount_succ_le ξ θ 0 x k
  have hmono : siteFireTime ξ θ 0 x i ≤ siteFireTime ξ θ 0 x (siteFireCount ξ θ 0 x k) := by
    rcases eq_or_lt_of_le hi_le with heq | hlt
    · rw [heq]
    · exact (siteFireTime_lt_of_lt_of_exists hξ hθ hlt ⟨k, rfl, hr⟩).le
  rw [siteFireTime_eq_fireArrivalTime hc hr1, fireArrivalTime_succ_zero_delta hξ hθ hr1]
  exact hmono.trans (le_max_right _ _)

/-- Transitive spatial monotonicity of `siteFireTime` under instant spread (`Δ = 0`): for `x ≤ y`,
if at least `i + 1` fires reach site `y`, then `siteFireTime ξ θ 0 x i ≤ siteFireTime ξ θ 0 y i`. -/
theorem siteFireTime_mono_left_zero_delta {ξ θ : ℕ → ℕ → ℝ} {x y i : ℕ}
    (hξ : ∀ z j, 0 < ξ z j) (hθ : ∀ z j, 0 ≤ θ z j) (hxy : x ≤ y)
    (hex : ∃ k, siteFireCount ξ θ 0 y k = i ∧ fireReaches ξ θ 0 y k) :
    siteFireTime ξ θ 0 x i ≤ siteFireTime ξ θ 0 y i := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    obtain ⟨k, hc, hr1⟩ := hex
    have hex_m : ∃ km, siteFireCount ξ θ 0 m km = i ∧ fireReaches ξ θ 0 m km := by
      have hi_le : i ≤ siteFireCount ξ θ 0 m k := hc ▸ siteFireCount_succ_le ξ θ 0 m k
      rcases eq_or_lt_of_le hi_le with heq | hlt
      · exact ⟨k, heq.symm, fireReaches_of_succ hr1⟩
      · obtain ⟨km, _, hcm, hrm⟩ := exists_lt_siteFireCount_eq hlt
        exact ⟨km, hcm, hrm⟩
    exact (ih hex_m).trans (siteFireTime_le_succ_zero_delta (hξ m) (hθ m) ⟨k, hc, hr1⟩)

end UnboundedAndRegimes

end Papers.arxiv_2411_13419
