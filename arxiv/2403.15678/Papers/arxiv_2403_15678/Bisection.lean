module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bisection Bias-Calibration Recurrences, Convergence, Uniqueness, and Termination

Scalar bisection and Conservative Active Subspace Method (CASM) tail-bound bias-calibration
recurrences, geometric bracket halving, monotone-continuous greatest-root convergence, unsaturated
strict-monotone uniqueness, and finite-step tolerance stopping guarantees from Sections 3.2 and 3.3
of `arXiv:2403.15678v1`, formalized in Lean under standard Lean axioms.

## Main declarations

* `Bisection.BisectionState`, `Bisection.bisectionMid`, `Bisection.bisectionStep`,
  `Bisection.bisectionIter`, `Bisection.casmTailStep`, `Bisection.casmTailIter`.
* `Bisection.casmTailStep_eq_bisectionStep`, `Bisection.casmTailIter_eq_bisectionIter`,
  `Bisection.casmTailStep_eq_bisectionStep_one_sub`,
  `Bisection.casmTailIter_eq_bisectionIter_one_sub`.
* `Bisection.bisectionIter_upper_sub_lower`, `Bisection.bisectionIter_bounds`,
  `Bisection.isGreatest_and_tendsto_bisectionIter_of_monotoneOn_continuousOn`,
  `Bisection.exists_tendsto_bisectionIter_of_monotoneOn_continuousOn`,
  `Bisection.eq_of_mem_Icc_of_g_eq_of_strictMonoOn_Ioo`,
  `Bisection.existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo`,
  `Bisection.exists_nat_abs_g_bisectionMid_sub_le`,
  `Bisection.exists_unique_ramp_bisection_witness`.

## Source correspondence

* Sections 3.2 and 3.3 (`\label{algo:casm}`, `\label{algo:casmsamp}`, `draft.tex:378-405, 422-444`):
  `Bisection.BisectionState`, `Bisection.bisectionMid`, `Bisection.bisectionStep`,
  `Bisection.bisectionIter`, `Bisection.casmTailStep`, `Bisection.casmTailIter`,
  `Bisection.casmTailIter_eq_bisectionIter`, `Bisection.bisectionIter_upper_sub_lower`,
  `Bisection.exists_tendsto_bisectionIter_of_monotoneOn_continuousOn`,
  `Bisection.existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo`,
  `Bisection.exists_nat_abs_g_bisectionMid_sub_le`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2403_15678

namespace Bisection

/-! ### Bisection Recurrences, Bracket Invariants, Convergence, Uniqueness, and Termination -/

section Bisection

/-- Current scalar bisection search bracket $[\beta_l, \beta_m]$ in $\mathbb{R}$. -/
@[ext]
structure BisectionState where
  /-- Lower bracket endpoint $\beta_l$. -/
  lower : ℝ
  /-- Upper bracket endpoint $\beta_m$. -/
  upper : ℝ

/-- Midpoint $\beta = (\beta_l + \beta_m) / 2$ of a `Bisection.BisectionState`. -/
noncomputable def bisectionMid (st : BisectionState) : ℝ := (st.lower + st.upper) / 2

/-- Defining formula for `Bisection.bisectionMid`. -/
lemma bisectionMid_def (st : BisectionState) : bisectionMid st = (st.lower + st.upper) / 2 := rfl

@[simp, grind =]
lemma bisectionMid_mk (l u : ℝ) : bisectionMid ⟨l, u⟩ = (l + u) / 2 := rfl

/-- Single bisection update step for calibrating a scalar bias $\beta$ so that $g(\beta)$ matches a
target probability level $\tau$: if $g(\beta) > \tau$ at the midpoint $\beta$, the upper endpoint
moves down to $\beta$; otherwise the lower endpoint moves up to $\beta$. -/
noncomputable def bisectionStep (g : ℝ → ℝ) (τ : ℝ) (st : BisectionState) : BisectionState :=
  if τ < g (bisectionMid st) then ⟨st.lower, bisectionMid st⟩ else ⟨bisectionMid st, st.upper⟩

/-- Defining formula for `Bisection.bisectionStep`. -/
lemma bisectionStep_def (g : ℝ → ℝ) (τ : ℝ) (st : BisectionState) :
    bisectionStep g τ st =
      if τ < g (bisectionMid st) then ⟨st.lower, bisectionMid st⟩
      else ⟨bisectionMid st, st.upper⟩ := rfl

/-- $n$-fold bisection bracket starting from $[0, \beta_m]$ under
`Bisection.bisectionStep`. -/
noncomputable def bisectionIter (g : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) : BisectionState :=
  (bisectionStep g τ)^[n] ⟨0, βm⟩

/-- Defining formula for `Bisection.bisectionIter`. -/
lemma bisectionIter_def (g : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) :
    bisectionIter g τ βm n = (bisectionStep g τ)^[n] ⟨0, βm⟩ := rfl

@[simp, grind =]
lemma bisectionIter_zero (g : ℝ → ℝ) (τ βm : ℝ) : bisectionIter g τ βm 0 = ⟨0, βm⟩ := rfl

/-- One-step recurrence for `Bisection.bisectionIter`. -/
lemma bisectionIter_succ (g : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) :
    bisectionIter g τ βm (n + 1) = bisectionStep g τ (bisectionIter g τ βm n) :=
  Function.iterate_succ_apply' (bisectionStep g τ) n ⟨0, βm⟩

/-- Single bias-calibration step of the tail-bound bisection procedure: when the estimated mean at
the midpoint $\beta$ is nonpositive, the lower bracket endpoint advances to $\beta$; otherwise
$1 - \mathrm{chernoffFn}(\beta)$ is compared against $\tau$. -/
noncomputable def casmTailStep (meanFn chernoffFn : ℝ → ℝ) (τ : ℝ)
    (st : BisectionState) : BisectionState :=
  let β := bisectionMid st
  if meanFn β ≤ 0 then ⟨β, st.upper⟩
  else if τ < 1 - chernoffFn β then ⟨st.lower, β⟩
  else ⟨β, st.upper⟩

/-- Defining formula for `Bisection.casmTailStep`. -/
lemma casmTailStep_def (meanFn chernoffFn : ℝ → ℝ) (τ : ℝ) (st : BisectionState) :
    casmTailStep meanFn chernoffFn τ st =
      let β := bisectionMid st
      if meanFn β ≤ 0 then ⟨β, st.upper⟩
      else if τ < 1 - chernoffFn β then ⟨st.lower, β⟩
      else ⟨β, st.upper⟩ := rfl

/-- $n$-fold tail-bound bisection bracket starting from $[0, \beta_m]$ under
`Bisection.casmTailStep`. -/
noncomputable def casmTailIter (meanFn chernoffFn : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) : BisectionState :=
  (casmTailStep meanFn chernoffFn τ)^[n] ⟨0, βm⟩

/-- Defining formula for `Bisection.casmTailIter`. -/
lemma casmTailIter_def (meanFn chernoffFn : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) :
    casmTailIter meanFn chernoffFn τ βm n = (casmTailStep meanFn chernoffFn τ)^[n] ⟨0, βm⟩ := rfl

@[simp, grind =]
lemma casmTailIter_zero (meanFn chernoffFn : ℝ → ℝ) (τ βm : ℝ) :
    casmTailIter meanFn chernoffFn τ βm 0 = ⟨0, βm⟩ := rfl

/-- One-step recurrence for `Bisection.casmTailIter`. -/
lemma casmTailIter_succ (meanFn chernoffFn : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) :
    casmTailIter meanFn chernoffFn τ βm (n + 1) =
      casmTailStep meanFn chernoffFn τ (casmTailIter meanFn chernoffFn τ βm n) :=
  Function.iterate_succ_apply' (casmTailStep meanFn chernoffFn τ) n ⟨0, βm⟩

/-- Whenever the tolerance $\tau$ is nonnegative, `Bisection.casmTailStep` coincides with
`Bisection.bisectionStep` applied to the clamped tail-bound criterion
$\beta \mapsto \text{if } \mathrm{meanFn}(\beta) \le 0 \text{ then } 0 \text{ else } 1 -
\mathrm{chernoffFn}(\beta)$. -/
theorem casmTailStep_eq_bisectionStep (meanFn chernoffFn : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (st : BisectionState) :
    casmTailStep meanFn chernoffFn τ st =
      bisectionStep (fun β ↦ if meanFn β ≤ 0 then 0 else 1 - chernoffFn β) τ st := by
  rw [casmTailStep_def, bisectionStep_def]
  dsimp only
  by_cases hm : meanFn (bisectionMid st) ≤ 0
  · have hnot : ¬ τ < 0 := not_lt.mpr hτ
    simp only [hm, hnot, ↓reduceIte]
  · simp only [hm, ↓reduceIte]

/-- Whenever $\tau \ge 0$, every iterate of `Bisection.casmTailIter` equals the
corresponding iterate of `Bisection.bisectionIter` for the clamped tail-bound criterion. -/
theorem casmTailIter_eq_bisectionIter (meanFn chernoffFn : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (βm : ℝ) (n : ℕ) :
    casmTailIter meanFn chernoffFn τ βm n =
      bisectionIter (fun β ↦ if meanFn β ≤ 0 then 0 else 1 - chernoffFn β) τ βm n := by
  rw [casmTailIter_def, bisectionIter_def,
    show casmTailStep meanFn chernoffFn τ =
      bisectionStep (fun β ↦ if meanFn β ≤ 0 then 0 else 1 - chernoffFn β) τ from
      funext (casmTailStep_eq_bisectionStep meanFn chernoffFn hτ)]

/-- When $\tau \ge 0$ and $\mathrm{meanFn}(\beta) \le 0 \implies 1 \le \mathrm{chernoffFn}(\beta)$,
`Bisection.casmTailStep` coincides directly with `bisectionStep (fun β ↦ 1 - chernoffFn β)
τ`. -/
theorem casmTailStep_eq_bisectionStep_one_sub {meanFn chernoffFn : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {st : BisectionState}
    (hch : meanFn (bisectionMid st) ≤ 0 → 1 ≤ chernoffFn (bisectionMid st)) :
    casmTailStep meanFn chernoffFn τ st = bisectionStep (fun β ↦ 1 - chernoffFn β) τ st := by
  rw [casmTailStep_def, bisectionStep_def]
  dsimp only
  by_cases hm : meanFn (bisectionMid st) ≤ 0
  · have hnot : ¬ τ < 1 - chernoffFn (bisectionMid st) := not_lt.mpr (by linarith [hch hm])
    simp only [hm, hnot, ↓reduceIte]
  · simp only [hm, ↓reduceIte]

/-- Iterate version of `Bisection.casmTailStep_eq_bisectionStep_one_sub` when
$\mathrm{meanFn}(\beta) \le 0 \implies 1 \le \mathrm{chernoffFn}(\beta)$ holds globally. -/
theorem casmTailIter_eq_bisectionIter_one_sub {meanFn chernoffFn : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hch : ∀ β, meanFn β ≤ 0 → 1 ≤ chernoffFn β) (βm : ℝ) (n : ℕ) :
    casmTailIter meanFn chernoffFn τ βm n =
      bisectionIter (fun β ↦ 1 - chernoffFn β) τ βm n := by
  rw [casmTailIter_def, bisectionIter_def,
    show casmTailStep meanFn chernoffFn τ = bisectionStep (fun β ↦ 1 - chernoffFn β) τ from
      funext fun st ↦ casmTailStep_eq_bisectionStep_one_sub hτ (hch (bisectionMid st))]

/-- Each step of `Bisection.bisectionStep` halves the signed bracket width. -/
theorem bisectionStep_upper_sub_lower (g : ℝ → ℝ) (τ : ℝ) (st : BisectionState) :
    (bisectionStep g τ st).upper - (bisectionStep g τ st).lower = (st.upper - st.lower) / 2 := by
  rw [bisectionStep_def, bisectionMid_def]
  split_ifs <;> ring

/-- Exact geometric bracket width after $n$ bisection steps:
$(\mathrm{bisectionIter}\,g\,\tau\,\beta_m\,n).\mathrm{upper} -
(\mathrm{bisectionIter}\,g\,\tau\,\beta_m\,n).\mathrm{lower} = \beta_m / 2^n$. -/
theorem bisectionIter_upper_sub_lower (g : ℝ → ℝ) (τ βm : ℝ) (n : ℕ) :
    (bisectionIter g τ βm n).upper - (bisectionIter g τ βm n).lower = βm / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [bisectionIter_succ, bisectionStep_upper_sub_lower, ih, pow_succ, div_div]

/-- Ordering and containment invariants of `Bisection.bisectionIter` when $0 \le \beta_m$:
at every iteration $n$, $0 \le \beta_{l,n} \le \beta_n \le \beta_{m,n} \le \beta_m$. -/
theorem bisectionIter_bounds (g : ℝ → ℝ) (τ : ℝ) {βm : ℝ} (hβm : 0 ≤ βm) (n : ℕ) :
    0 ≤ (bisectionIter g τ βm n).lower ∧
      (bisectionIter g τ βm n).lower ≤ bisectionMid (bisectionIter g τ βm n) ∧
      bisectionMid (bisectionIter g τ βm n) ≤ (bisectionIter g τ βm n).upper ∧
      (bisectionIter g τ βm n).upper ≤ βm := by
  have hlu : ∀ k : ℕ, 0 ≤ (bisectionIter g τ βm k).lower ∧
      (bisectionIter g τ βm k).lower ≤ (bisectionIter g τ βm k).upper ∧
      (bisectionIter g τ βm k).upper ≤ βm := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, hβm, le_rfl⟩
    | succ k ih =>
      obtain ⟨h0l, hlu_k, huβ⟩ := ih
      rw [bisectionIter_succ, bisectionStep_def, bisectionMid_def]
      split_ifs
      · exact ⟨h0l, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, huβ⟩
  obtain ⟨h0l, hlu_n, huβ⟩ := hlu n
  rw [bisectionMid_def]
  exact ⟨h0l, by linarith, by linarith, huβ⟩

/-- Every midpoint generated by `Bisection.bisectionIter` lies in $[0, \beta_m]$ when
$0 \le \beta_m$. -/
theorem bisectionMid_bisectionIter_mem_Icc (g : ℝ → ℝ) (τ : ℝ) {βm : ℝ} (hβm : 0 ≤ βm) (n : ℕ) :
    bisectionMid (bisectionIter g τ βm n) ∈ Set.Icc 0 βm := by
  obtain ⟨h1, h2, h3, h4⟩ := bisectionIter_bounds g τ hβm n
  exact ⟨h1.trans h2, h3.trans h4⟩

/-- Monotonicity of the lower bracket sequence of `Bisection.bisectionIter` when
$0 \le \beta_m$. -/
theorem bisectionIter_lower_mono (g : ℝ → ℝ) (τ : ℝ) {βm : ℝ} (hβm : 0 ≤ βm) :
    Monotone (fun n ↦ (bisectionIter g τ βm n).lower) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨_, hlm, _, _⟩ := bisectionIter_bounds g τ hβm n
  rw [bisectionIter_succ, bisectionStep_def]
  split_ifs <;> [exact le_rfl; exact hlm]

/-- Antitonicity of the upper bracket sequence of `Bisection.bisectionIter` when
$0 \le \beta_m$. -/
theorem bisectionIter_upper_anti (g : ℝ → ℝ) (τ : ℝ) {βm : ℝ} (hβm : 0 ≤ βm) :
    Antitone (fun n ↦ (bisectionIter g τ βm n).upper) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  obtain ⟨_, _, hmu, _⟩ := bisectionIter_bounds g τ hβm n
  rw [bisectionIter_succ, bisectionStep_def]
  split_ifs <;> [exact hmu; exact le_rfl]

private lemma bisectionIter_sign_invariants {g : ℝ → ℝ} {τ βm : ℝ} (hg0 : g 0 ≤ τ)
    (hgβm : τ ≤ g βm) (n : ℕ) :
    g (bisectionIter g τ βm n).lower ≤ τ ∧
      ((bisectionIter g τ βm n).upper = βm ∧ τ ≤ g βm ∨
        τ < g (bisectionIter g τ βm n).upper) := by
  induction n with
  | zero => exact ⟨hg0, Or.inl ⟨rfl, hgβm⟩⟩
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih
    rw [bisectionIter_succ, bisectionStep_def]
    split_ifs with hlt
    · exact ⟨hl, Or.inr hlt⟩
    · exact ⟨le_of_not_gt hlt, hu⟩

private lemma tendsto_div_two_pow_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / 2 ^ n) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hrew : (fun n : ℕ ↦ c / 2 ^ n) = fun n : ℕ ↦ c * ((2 : ℝ)⁻¹) ^ n := by
    ext n; rw [inv_pow, div_eq_mul_inv]
  rw [hrew, ← mul_zero c]
  exact hgeom.const_mul c

/-- Sharp convergence theorem for `Bisection.bisectionIter` on a monotone continuous target
$g : \mathbb{R} \to \mathbb{R}$ over $[0, \beta_m]$: because ties $g(\beta) = \tau$ advance the
lower bracket endpoint, the midpoints converge at geometric rate $\beta_m / 2^{n+1}$ specifically
to the greatest root $\beta^* = \sup \{\beta \in [0, \beta_m] \mid g(\beta) \le \tau\}$ of
$g(\beta) = \tau$ in $[0, \beta_m]$. -/
theorem isGreatest_and_tendsto_bisectionIter_of_monotoneOn_continuousOn {g : ℝ → ℝ} {τ βm : ℝ}
    (hβm : 0 ≤ βm) (hmono : MonotoneOn g (Set.Icc 0 βm))
    (hcont : ContinuousOn g (Set.Icc 0 βm)) (hg0 : g 0 ≤ τ) (hgβm : τ ≤ g βm) :
    ∃ βStar ∈ Set.Icc 0 βm,
      IsGreatest {β ∈ Set.Icc 0 βm | g β = τ} βStar ∧
      Tendsto (fun n ↦ bisectionMid (bisectionIter g τ βm n)) atTop (𝓝 βStar) ∧
      ∀ n, |bisectionMid (bisectionIter g τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) := by
  let S : Set ℝ := {β ∈ Set.Icc 0 βm | g β ≤ τ}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hβm⟩, hg0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨βm, fun _ hx ↦ hx.1.2⟩
  let βStar : ℝ := sSup S
  have hβStar_mem : βStar ∈ Set.Icc 0 βm :=
    ⟨le_csSup hSbdd h0S, csSup_le hSne fun _ hx ↦ hx.1.2⟩
  have hbracket : ∀ n : ℕ,
      (bisectionIter g τ βm n).lower ≤ βStar ∧ βStar ≤ (bisectionIter g τ βm n).upper := by
    intro n
    obtain ⟨h0l, hlm, hmu, huβ⟩ := bisectionIter_bounds g τ hβm n
    obtain ⟨hgl, hgu⟩ := bisectionIter_sign_invariants hg0 hgβm n
    refine ⟨le_csSup hSbdd ⟨⟨h0l, (hlm.trans hmu).trans huβ⟩, hgl⟩, ?_⟩
    rcases hgu with ⟨hu_eq, _⟩ | hlt
    · rw [hu_eq]
      exact hβStar_mem.2
    · refine csSup_le hSne fun x hx ↦ ?_
      by_contra hnot
      have hgle := hmono ⟨(h0l.trans hlm).trans hmu, huβ⟩ hx.1 (le_of_not_ge hnot)
      linarith [hx.2]
  have herr : ∀ n : ℕ, |bisectionMid (bisectionIter g τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) := by
    intro n
    obtain ⟨hlβ, hβu⟩ := hbracket n
    have hhalf : ((bisectionIter g τ βm n).upper - (bisectionIter g τ βm n).lower) / 2 =
        βm / 2 ^ (n + 1) := by
      rw [bisectionIter_upper_sub_lower g τ βm n, pow_succ, div_div]
    rw [bisectionMid_def, abs_le]
    constructor <;> linarith
  have htendsto_mid : Tendsto (fun n ↦ bisectionMid (bisectionIter g τ βm n)) atTop (𝓝 βStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_div_two_pow_atTop (βm / 2))
    rw [Real.dist_eq, show βm / 2 / 2 ^ n = βm / 2 ^ (n + 1) by rw [div_div, ← pow_succ']]
    exact herr n
  have htendsto_low : Tendsto (fun n ↦ (bisectionIter g τ βm n).lower) atTop (𝓝 βStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_div_two_pow_atTop βm)
    obtain ⟨hlβ, hβu⟩ := hbracket n
    have hlen := bisectionIter_upper_sub_lower g τ βm n
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlβ)]
    linarith
  have htendsto_up : Tendsto (fun n ↦ (bisectionIter g τ βm n).upper) atTop (𝓝 βStar) := by
    have hsum : (fun n ↦ (bisectionIter g τ βm n).upper) =
        fun n ↦ (bisectionIter g τ βm n).lower + βm / 2 ^ n := by
      ext n; linarith [bisectionIter_upper_sub_lower g τ βm n]
    rw [hsum, ← add_zero βStar]
    exact htendsto_low.add (tendsto_div_two_pow_atTop βm)
  have hgβStar_le : g βStar ≤ τ := by
    have hlow_mem : ∀ n : ℕ, (bisectionIter g τ βm n).lower ∈ Set.Icc 0 βm := fun n ↦ by
      obtain ⟨h0l, hlm, hmu, huβ⟩ := bisectionIter_bounds g τ hβm n
      exact ⟨h0l, (hlm.trans hmu).trans huβ⟩
    have hgtend : Tendsto (fun n ↦ g (bisectionIter g τ βm n).lower) atTop (𝓝 (g βStar)) :=
      (hcont βStar hβStar_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htendsto_low, Eventually.of_forall hlow_mem⟩)
    exact le_of_tendsto' hgtend fun n ↦ (bisectionIter_sign_invariants hg0 hgβm n).1
  have hgβStar_ge : τ ≤ g βStar := by
    have hup_mem : ∀ n : ℕ, (bisectionIter g τ βm n).upper ∈ Set.Icc 0 βm := fun n ↦ by
      obtain ⟨h0l, hlm, hmu, huβ⟩ := bisectionIter_bounds g τ hβm n
      exact ⟨(h0l.trans hlm).trans hmu, huβ⟩
    have hgtend : Tendsto (fun n ↦ g (bisectionIter g τ βm n).upper) atTop (𝓝 (g βStar)) :=
      (hcont βStar hβStar_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htendsto_up, Eventually.of_forall hup_mem⟩)
    refine ge_of_tendsto' hgtend fun n ↦ ?_
    rcases (bisectionIter_sign_invariants hg0 hgβm n).2 with ⟨hu_eq, h⟩ | hlt
    · rw [hu_eq]
      exact h
    · exact hlt.le
  have hgβStar : g βStar = τ := le_antisymm hgβStar_le hgβStar_ge
  exact ⟨βStar, hβStar_mem, ⟨⟨hβStar_mem, hgβStar⟩, fun β hβ ↦ le_csSup hSbdd ⟨hβ.1, hβ.2.le⟩⟩,
    htendsto_mid, herr⟩

/-- Convergence theorem for `Bisection.bisectionIter`: if $0 \le \beta_m$ and $g$ is
monotone and continuous on $[0, \beta_m]$ with $g(0) \le \tau \le g(\beta_m)$, then there exists
$\beta^* \in [0, \beta_m]$ with $g(\beta^*) = \tau$ to which the bisection midpoints converge at
geometric rate $|\beta_n - \beta^*| \le \beta_m / 2^{n+1}$. -/
theorem exists_tendsto_bisectionIter_of_monotoneOn_continuousOn {g : ℝ → ℝ} {τ βm : ℝ}
    (hβm : 0 ≤ βm) (hmono : MonotoneOn g (Set.Icc 0 βm))
    (hcont : ContinuousOn g (Set.Icc 0 βm)) (hg0 : g 0 ≤ τ) (hgβm : τ ≤ g βm) :
    ∃ βStar ∈ Set.Icc 0 βm,
      g βStar = τ ∧
      Tendsto (fun n ↦ bisectionMid (bisectionIter g τ βm n)) atTop (nhds βStar) ∧
      ∀ n, |bisectionMid (bisectionIter g τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) := by
  obtain ⟨βStar, hmem, hgreat, htendsto, herr⟩ :=
    isGreatest_and_tendsto_bisectionIter_of_monotoneOn_continuousOn hβm hmono hcont hg0 hgβm
  exact ⟨βStar, hmem, hgreat.1.2, htendsto, herr⟩

/-- Root uniqueness on $[0, \beta_m]$ when $g$ is strictly monotone on the unsaturated locus
$\{\beta \in [0, \beta_m] \mid g(\beta) \in (0, 1)\}$ and $\tau \in (0, 1)$. -/
theorem eq_of_mem_Icc_of_g_eq_of_strictMonoOn_Ioo {g : ℝ → ℝ} {τ βm β₁ β₂ : ℝ}
    (hstrict : StrictMonoOn g {β ∈ Set.Icc 0 βm | g β ∈ Set.Ioo 0 1})
    (hτ : τ ∈ Set.Ioo 0 1) (h₁ : β₁ ∈ Set.Icc 0 βm) (h₂ : β₂ ∈ Set.Icc 0 βm)
    (hg₁ : g β₁ = τ) (hg₂ : g β₂ = τ) :
    β₁ = β₂ :=
  hstrict.injOn ⟨h₁, hg₁.symm ▸ hτ⟩ ⟨h₂, hg₂.symm ▸ hτ⟩ (hg₁.trans hg₂.symm)

/-- Existence, uniqueness, and geometric bisection convergence when $g$ is monotone and continuous
on $[0, \beta_m]$, strictly monotone on $\{\beta \in [0, \beta_m] \mid g(\beta) \in (0, 1)\}$, and
$g(0) \le \tau \le g(\beta_m)$ with $\tau \in (0, 1)$. -/
theorem existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo {g : ℝ → ℝ} {τ βm : ℝ}
    (hβm : 0 ≤ βm) (hmono : MonotoneOn g (Set.Icc 0 βm))
    (hcont : ContinuousOn g (Set.Icc 0 βm))
    (hstrict : StrictMonoOn g {β ∈ Set.Icc 0 βm | g β ∈ Set.Ioo 0 1})
    (hτ : τ ∈ Set.Ioo 0 1) (hg0 : g 0 ≤ τ) (hgβm : τ ≤ g βm) :
    ∃! βStar, βStar ∈ Set.Icc 0 βm ∧ g βStar = τ ∧
      Tendsto (fun n ↦ bisectionMid (bisectionIter g τ βm n)) atTop (nhds βStar) ∧
      ∀ n, |bisectionMid (bisectionIter g τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) := by
  obtain ⟨βStar, hmem, hg, htendsto, herr⟩ :=
    exists_tendsto_bisectionIter_of_monotoneOn_continuousOn hβm hmono hcont hg0 hgβm
  refine ⟨βStar, ⟨hmem, hg, htendsto, herr⟩, ?_⟩
  rintro β' ⟨hmem', hg', _, _⟩
  exact eq_of_mem_Icc_of_g_eq_of_strictMonoOn_Ioo hstrict hτ hmem' hmem hg' hg

/-- Finite-step stopping guarantee for the bisection loop criterion $|g(\beta_n) - \tau| \le
\delta$: for every $\delta > 0$, all sufficiently large $n \ge N$ satisfy
$|g(\mathrm{bisectionMid}(\mathrm{bisectionIter}\,g\,\tau\,\beta_m\,n)) - \tau| \le \delta$. -/
theorem exists_nat_abs_g_bisectionMid_sub_le {g : ℝ → ℝ} {τ βm : ℝ} (hβm : 0 ≤ βm)
    (hmono : MonotoneOn g (Set.Icc 0 βm)) (hcont : ContinuousOn g (Set.Icc 0 βm))
    (hg0 : g 0 ≤ τ) (hgβm : τ ≤ g βm) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, |g (bisectionMid (bisectionIter g τ βm n)) - τ| ≤ δ := by
  obtain ⟨βStar, hmem, hg, htendsto, _⟩ :=
    exists_tendsto_bisectionIter_of_monotoneOn_continuousOn hβm hmono hcont hg0 hgβm
  have hnhds : Tendsto (fun n ↦ bisectionMid (bisectionIter g τ βm n)) atTop
      (𝓝[Set.Icc 0 βm] βStar) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htendsto, Eventually.of_forall (bisectionMid_bisectionIter_mem_Icc g τ hβm)⟩
  have hgtend : Tendsto (fun n ↦ g (bisectionMid (bisectionIter g τ βm n))) atTop (𝓝 (g βStar)) :=
    (hcont βStar hmem).tendsto.comp hnhds
  rw [hg] at hgtend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgtend δ hδ
  exact ⟨N, fun n hn ↦ Real.dist_eq _ _ ▸ (hN n hn).le⟩

/-- Non-degenerate benchmark witness for saturating cumulative probability curves: the continuous
ramp $g(\beta) = \min(1, \max(0, \beta / 2))$ on $[0, 4]$ is constant on $[2, 4]$ (hence not
strictly monotone on $[0, 4]$), yet satisfies all hypotheses of
`Bisection.existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo` for every
$\tau \in (0, 1)$, converging to the unique calibrated bias $\beta^* = 2 \tau$. -/
theorem exists_unique_ramp_bisection_witness {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    let g : ℝ → ℝ := fun β ↦ min 1 (max 0 (β / 2))
    g 2 = g 4 ∧
      Tendsto (fun n ↦ bisectionMid (bisectionIter g τ 4 n)) atTop (𝓝 (2 * τ)) ∧
      ∀ n, |bisectionMid (bisectionIter g τ 4 n) - 2 * τ| ≤ 4 / 2 ^ (n + 1) := by
  intro g
  have hlin : ∀ x : ℝ, g x ∈ Set.Ioo 0 1 → g x = x / 2 := by
    rintro x ⟨hx0, hx1⟩
    dsimp only [g] at hx0 hx1 ⊢
    have hmax : max 0 (x / 2) = x / 2 := by
      rcases le_total 0 (x / 2) with h | h
      · exact max_eq_right h
      · rw [max_eq_left h, min_eq_right zero_le_one] at hx0; exact absurd hx0 (lt_irrefl 0)
    rw [hmax] at hx1 ⊢
    rcases le_total 1 (x / 2) with h | h
    · rw [min_eq_left h] at hx1; exact absurd hx1 (lt_irrefl 1)
    · exact min_eq_right h
  have hmono : MonotoneOn g (Set.Icc 0 4) := fun _ _ _ _ hab ↦
    min_le_min_left 1 (max_le_max_left 0 (by linarith))
  have hcont : ContinuousOn g (Set.Icc 0 4) :=
    (continuous_const.min (continuous_const.max (continuous_id.div_const 2))).continuousOn
  have hstrict : StrictMonoOn g {β ∈ Set.Icc 0 4 | g β ∈ Set.Ioo 0 1} := by
    rintro a ⟨_, ha⟩ b ⟨_, hb⟩ hab
    rw [hlin a ha, hlin b hb]; linarith
  have hg0 : g 0 ≤ τ := by dsimp only [g]; norm_num; exact hτ.1.le
  have hg4 : τ ≤ g 4 := by dsimp only [g]; norm_num; exact hτ.2.le
  obtain ⟨βStar, ⟨hmem, hgβ, htend, herr⟩, _⟩ :=
    existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo (by norm_num : (0 : ℝ) ≤ 4) hmono hcont
      hstrict hτ hg0 hg4
  have h2τ_mem : 2 * τ ∈ Set.Icc (0 : ℝ) 4 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hg2τ : g (2 * τ) = τ := by
    dsimp only [g]
    rw [show 2 * τ / 2 = τ by ring, max_eq_right hτ.1.le, min_eq_right hτ.2.le]
  rw [eq_of_mem_Icc_of_g_eq_of_strictMonoOn_Ioo hstrict hτ h2τ_mem hmem hg2τ hgβ]
  exact ⟨by dsimp only [g]; norm_num, htend, herr⟩

end Bisection

end Bisection

end Papers.arxiv_2403_15678
