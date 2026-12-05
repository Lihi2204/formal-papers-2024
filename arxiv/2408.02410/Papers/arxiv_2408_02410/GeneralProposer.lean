module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_02410.EquilibriumFormula
public import Papers.arxiv_2408_02410.ResponderComplementarity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $(K, L)$ Proposers' Strategy: Symmetry, Uniqueness, and Second-Order Optimality

Formalization of Section "$K$ Proposers and $L$ Responders — Proposers' Strategy"
(`arXiv:2408.02410v1`, `main.tex` lines 305–362) and Supplementary Information Section
"Proposers' Subgame-Perfect Nash Strategy" (`supplementary.tex` lines 303–496):
- SI Lemma 3: monotonicity and positivity of
  $f_L(x) = (1 - (1 - x)^L - L x (1 - x)^{L-1})/x^2$ ($f_L(0) = L(L-1)/2$) on $[0, 1]$ via the
  recurrence $f_{N+1}(x) = f_N(x) + N (1 - x)^{N-1}$;
- SI Lemma 4: monotonicity and positivity of
  $a_L(x) = L (1 - x)^{L-1} / f_L(x)$ ($a_L(0) = 2/(L-1)$) on $[0, 1]$ and the cross-ratio
  inequality $a_L(p_2)(1 - p_1)^{L-1} \ge a_L(p_1)(1 - p_2)^{L-1}$ for $0 \le p_1 < p_2 \le 1$;
- SI Theorem 3: proof that every interior solution of the
  proposers' first-order criticality system
  is symmetric ($p_i = 1/K$, $s_i = s^*(K, L)$ from `\label{eq:final_Nash}`);
- SI Proposition 1: strict negativity of the second derivative
  $\partial^2 \Pi_{P,i} / \partial s_i^2|_{s = s^*} < 0$ at the symmetric equilibrium for all
  $K \ge 2, L \ge 2$.

## Main declarations

- `Papers.arxiv_2408_02410.propCurvatureWeight`,
  `Papers.arxiv_2408_02410.propCurvatureWeight_succ`,
  `Papers.arxiv_2408_02410.propCurvatureWeight_eq_sum_range`,
  `Papers.arxiv_2408_02410.propCurvatureWeight_antitoneOn`,
  `Papers.arxiv_2408_02410.propCurvatureWeight_strictAntiOn`,
  `Papers.arxiv_2408_02410.propCurvatureWeight_bounds`: SI Lemma 3.
- `Papers.arxiv_2408_02410.propAsymAuxFn`,
  `Papers.arxiv_2408_02410.propAsymAuxFn_strictAntiOn`,
  `Papers.arxiv_2408_02410.propAsymAuxFn_cross_le`: SI Lemma 4 and cross-ratio bound.
- `Papers.arxiv_2408_02410.IsInteriorProposerStationary`,
  `Papers.arxiv_2408_02410.interiorProposerStationary_symmetric`,
  `Papers.arxiv_2408_02410.isInteriorProposerStationary_equilibriumOffer`,
  `Papers.arxiv_2408_02410.isInteriorProposerStationary_iff`: SI Theorem 3 symmetry, existence
  witness at $s^*(K, L)$, and exact characterization.
- `Papers.arxiv_2408_02410.hasDerivAt_symmWeightFn`,
  `Papers.arxiv_2408_02410.deriv_symmWeightFn`,
  `Papers.arxiv_2408_02410.hasDerivAt_propCurvatureWeight`,
  `Papers.arxiv_2408_02410.deriv_propCurvatureWeight`,
  `Papers.arxiv_2408_02410.hasDerivAt_clampedInvSymmWeight`,
  `Papers.arxiv_2408_02410.proposerSecondDerivAt`,
  `Papers.arxiv_2408_02410.proposerSecondDerivAt_neg_of_symmetric_equilibrium`,
  `Papers.arxiv_2408_02410.proposerSecondDerivAt_equilibriumOffer_neg`: exact `HasDerivAt`
  formulas for $f$, $f_L$, and $f_0^{-1}$, and SI Proposition 1 strict second-derivative negativity.

## Source correspondence

Anchored to `main.tex` (`\label{sec:generalPR}`, lines 305–362)
and `supplementary.tex` (`\label{app:subs_symmetry}`, lines 303–496).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. SI Lemma 3: Curvature Weight Function $f_L(x)$ -/

section ProposerCurvatureWeight

/-- Auxiliary function $f_L(x) = (1 - (1 - x)^L - L x (1 - x)^{L-1})/x^2$ with
$f_L(0) = L(L - 1)/2$ (`supplementary.tex` Lemma 3). -/
noncomputable def propCurvatureWeight (L : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then ((L : ℝ) * ((L : ℝ) - 1)) / 2
  else (1 - (1 - x) ^ L - (L : ℝ) * x * (1 - x) ^ (L - 1)) / x ^ 2

/-- Definitional equality for `propCurvatureWeight`. -/
theorem propCurvatureWeight_def (L : ℕ) (x : ℝ) :
    propCurvatureWeight L x =
      if x = 0 then ((L : ℝ) * ((L : ℝ) - 1)) / 2
      else (1 - (1 - x) ^ L - (L : ℝ) * x * (1 - x) ^ (L - 1)) / x ^ 2 := rfl

/-- Endpoint value $f_L(0) = L(L - 1)/2$. -/
@[simp]
theorem propCurvatureWeight_zero (L : ℕ) :
    propCurvatureWeight L 0 = ((L : ℝ) * ((L : ℝ) - 1)) / 2 := by
  simp [propCurvatureWeight_def]

/-- Endpoint value $f_L(1) = 1$ for $L \ge 2$. -/
@[simp]
theorem propCurvatureWeight_one {L : ℕ} (hL : 2 ≤ L) : propCurvatureWeight L 1 = 1 := by
  simp only [propCurvatureWeight_def, one_ne_zero, ↓reduceIte, sub_self,
    zero_pow (by omega : L ≠ 0), zero_pow (by omega : L - 1 ≠ 0), mul_zero, sub_zero, one_pow,
    div_one]

/-- Base case $f_2(x) = 1$ identically (`supplementary.tex` line 318). -/
theorem propCurvatureWeight_two (x : ℝ) : propCurvatureWeight 2 x = 1 := by
  by_cases hx : x = 0
  · subst hx; norm_num [propCurvatureWeight_def]
  · simp only [propCurvatureWeight_def, hx, ↓reduceIte, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    rw [div_eq_iff hx2]
    ring

/-- Step recurrence $f_{N+1}(x) = f_N(x) + N (1 - x)^{N-1}$ for $N \ge 2$
(`supplementary.tex` line 327). -/
theorem propCurvatureWeight_succ {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    propCurvatureWeight (N + 1) x = propCurvatureWeight N x + (N : ℝ) * (1 - x) ^ (N - 1) := by
  by_cases hx : x = 0
  · subst hx
    simp only [propCurvatureWeight_zero, Nat.cast_add, Nat.cast_one, sub_zero, one_pow, mul_one]
    ring
  · simp only [propCurvatureWeight_def, hx, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hpow : (1 - x) ^ N = (1 - x) * (1 - x) ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ']
    field_simp [hx2]
    rw [pow_succ', hpow]
    ring

/-- Polynomial sum expansion $f_L(x) = \sum_{n=0}^{L-2} (n + 1)(1 - x)^n$ for $L \ge 2$. -/
theorem propCurvatureWeight_eq_sum_range {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    propCurvatureWeight L x =
      ∑ n ∈ Finset.range (L - 1), ((n + 1 : ℕ) : ℝ) * (1 - x) ^ n := by
  induction L, hL using Nat.le_induction with
  | base =>
    rw [propCurvatureWeight_two]
    simp
  | succ N hN ih =>
    rw [propCurvatureWeight_succ hN, ih, Nat.add_sub_cancel,
      show N = (N - 1) + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]

/-- Continuity of `propCurvatureWeight L` on all of $\mathbb{R}$ for $L \ge 2$ (SI Lemma 3). -/
theorem continuous_propCurvatureWeight {L : ℕ} (hL : 2 ≤ L) :
    Continuous (propCurvatureWeight L) := by
  have hfun : propCurvatureWeight L =
      fun x ↦ ∑ n ∈ Finset.range (L - 1), ((n + 1 : ℕ) : ℝ) * (1 - x) ^ n :=
    funext (propCurvatureWeight_eq_sum_range hL)
  rw [hfun]
  induction (L - 1) with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (continuous_const.mul ((continuous_const.sub continuous_id).pow m))

/-- **SI Lemma 3 (weak monotonicity)**: for $L \ge 2$, `propCurvatureWeight L` is non-increasing on
$[0, 1]$. -/
theorem propCurvatureWeight_antitoneOn {L : ℕ} (hL : 2 ≤ L) :
    AntitoneOn (propCurvatureWeight L) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [propCurvatureWeight_eq_sum_range hL, propCurvatureWeight_eq_sum_range hL]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hpow : (1 - y) ^ n ≤ (1 - x) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) n
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

/-- **SI Lemma 3 (`\label{lemma:minus_gi_decreasing}`, strict monotonicity)**: for $L > 2$,
`propCurvatureWeight L` is strictly decreasing on $[0, 1]$. -/
theorem propCurvatureWeight_strictAntiOn {L : ℕ} (hL : 2 < L) :
    StrictAntiOn (propCurvatureWeight L) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [propCurvatureWeight_eq_sum_range (by omega), propCurvatureWeight_eq_sum_range (by omega)]
  have hle : ∀ n ∈ Finset.range (L - 1),
      ((n + 1 : ℕ) : ℝ) * (1 - y) ^ n ≤ ((n + 1 : ℕ) : ℝ) * (1 - x) ^ n := fun n _ ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy.le 1) n) (Nat.cast_nonneg _)
  refine Finset.sum_lt_sum hle ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [Nat.reduceAdd, Nat.cast_ofNat, pow_one]
  linarith

/-- Lower bound $1 \le f_L(x)$ and strict positivity $0 < f_L(x)$ on $[0, 1]$ for $L \ge 2$
(SI Lemma 3). -/
theorem propCurvatureWeight_bounds {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    1 ≤ propCurvatureWeight L x ∧ 0 < propCurvatureWeight L x := by
  have hlo : 1 ≤ propCurvatureWeight L x := by
    rw [← propCurvatureWeight_one hL]
    exact propCurvatureWeight_antitoneOn hL hx ⟨zero_le_one, le_rfl⟩ hx.2
  exact ⟨hlo, zero_lt_one.trans_le hlo⟩

end ProposerCurvatureWeight

/-! ### 2. SI Lemma 4: Auxiliary Ratio $a_L(x)$ and Cross-Ratio Inequality -/

section ProposerAuxRatio

/-- Auxiliary function $a_L(x) = \frac{L x^2 (1 - x)^{L-1}}{1 - (1 - x)^L - L x (1 - x)^{L-1}}
= \frac{L (1 - x)^{L-1}}{f_L(x)}$ (`supplementary.tex` Lemma 4). -/
noncomputable def propAsymAuxFn (L : ℕ) (x : ℝ) : ℝ :=
  (L : ℝ) * (1 - x) ^ (L - 1) / propCurvatureWeight L x

/-- Definitional equality for `propAsymAuxFn`. -/
theorem propAsymAuxFn_def (L : ℕ) (x : ℝ) :
    propAsymAuxFn L x = (L : ℝ) * (1 - x) ^ (L - 1) / propCurvatureWeight L x := rfl

/-- Endpoint value $a_L(0) = 2 / (L - 1)$ for $L \ge 2$ (`supplementary.tex` line 336). -/
@[simp]
theorem propAsymAuxFn_zero {L : ℕ} (hL : 2 ≤ L) :
    propAsymAuxFn L 0 = 2 / ((L : ℝ) - 1) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hLm1 : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  simp only [propAsymAuxFn_def, sub_zero, one_pow, mul_one, propCurvatureWeight_zero]
  field_simp [hL0, hLm1]

/-- Endpoint value $a_L(1) = 0$ for $L \ge 2$ (`supplementary.tex` line 338). -/
@[simp]
theorem propAsymAuxFn_one {L : ℕ} (hL : 2 ≤ L) : propAsymAuxFn L 1 = 0 := by
  simp [propAsymAuxFn_def, zero_pow (by omega : L - 1 ≠ 0)]

/-- Positivity $0 < a_L(x)$ on $[0, 1)$ for $L \ge 2$ (SI Lemma 4). -/
theorem propAsymAuxFn_pos {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < propAsymAuxFn L x := by
  rw [propAsymAuxFn_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hf_pos := (propCurvatureWeight_bounds hL ⟨hx0, hx1.le⟩).2
  positivity

/-- Non-negativity $0 \le a_L(x)$ on $[0, 1]$ for $L \ge 2$. -/
theorem propAsymAuxFn_nonneg {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ propAsymAuxFn L x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [propAsymAuxFn_one hL]
  · exact (propAsymAuxFn_pos hL hx.1 hlt).le

private lemma propAsymAuxFn_numer_neg {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (- (L : ℝ) * x + x - 2) * (1 - x) ^ L - (L : ℝ) * x - x + 2 < 0 := by
  induction L, hL using Nat.le_induction with
  | base =>
    have h1 : (- ((2 : ℕ) : ℝ) * x + x - 2) * (1 - x) ^ 2 - ((2 : ℕ) : ℝ) * x - x + 2 =
        -x ^ 3 := by push_cast; ring
    rw [h1]
    have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
    linarith
  | succ N hN ih =>
    have hbern : 1 - ((N + 1 : ℕ) : ℝ) * x - (1 - x) ^ (N + 1) ≤ 0 := by
      have h := one_add_mul_le_pow (by linarith [hx.2] : (-2 : ℝ) ≤ -x) (N + 1)
      have h1 : 1 + ((N + 1 : ℕ) : ℝ) * (-x) ≤ (1 - x) ^ (N + 1) := by
        simpa [sub_eq_add_neg] using h
      linarith
    have hid :
        (- ((N + 1 : ℕ) : ℝ) * x + x - 2) * (1 - x) ^ (N + 1) -
          ((N + 1 : ℕ) : ℝ) * x - x + 2 =
        (1 - x) * ((- (N : ℝ) * x + x - 2) * (1 - x) ^ N - (N : ℝ) * x - x + 2) +
          x * (1 - ((N + 1 : ℕ) : ℝ) * x - (1 - x) ^ (N + 1)) := by
      push_cast; ring
    rw [hid]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have ht1 : (1 - x) * ((- (N : ℝ) * x + x - 2) * (1 - x) ^ N - (N : ℝ) * x - x + 2) < 0 :=
      mul_neg_of_pos_of_neg h1x ih
    have ht2 : x * (1 - ((N + 1 : ℕ) : ℝ) * x - (1 - x) ^ (N + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx.1.le hbern
    linarith

private lemma deriv_propAsymAuxFn_neg {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (propAsymAuxFn L) x < 0 := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hf_pos := (propCurvatureWeight_bounds hL ⟨hx.1.le, hx.2.le⟩).2
  have hDx_pos : 0 < 1 - (1 - x) ^ L - (L : ℝ) * x * (1 - x) ^ (L - 1) := by
    have hcurv : propCurvatureWeight L x =
        (1 - (1 - x) ^ L - (L : ℝ) * x * (1 - x) ^ (L - 1)) / x ^ 2 := by
      simp [propCurvatureWeight_def, hx0]
    have hmul : propCurvatureWeight L x * x ^ 2 =
        1 - (1 - x) ^ L - (L : ℝ) * x * (1 - x) ^ (L - 1) := by
      rw [hcurv, div_mul_cancel₀ _ (pow_ne_zero 2 hx0)]
    rw [← hmul]
    exact mul_pos hf_pos (sq_pos_of_ne_zero hx0)
  let N : ℝ → ℝ := fun t ↦ (L : ℝ) * t ^ 2 * (1 - t) ^ (L - 1)
  let D : ℝ → ℝ := fun t ↦ 1 - (1 - t) ^ L - (L : ℝ) * t * (1 - t) ^ (L - 1)
  have heq : ∀ᶠ t in nhds x, propAsymAuxFn L t = N t / D t := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    simp only [propAsymAuxFn_def, propCurvatureWeight_def, ht0, ↓reduceIte, N, D]
    field_simp [ht0]
  have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hpowL : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ L) ((L : ℝ) * (1 - x) ^ (L - 1) * (0 - 1)) x :=
    h1t.pow L
  have hpowLm1 :
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (L - 1))
        (((L - 1 : ℕ) : ℝ) * (1 - x) ^ (L - 1 - 1) * (0 - 1)) x :=
    h1t.pow (L - 1)
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * x ^ (2 - 1) * 1) x :=
    (hasDerivAt_id x).pow 2
  have hN : HasDerivAt N
      (((L : ℝ) * ((2 : ℝ) * x ^ (2 - 1) * 1)) * (1 - x) ^ (L - 1) +
        ((L : ℝ) * x ^ 2) * (((L - 1 : ℕ) : ℝ) * (1 - x) ^ (L - 1 - 1) * (0 - 1))) x :=
    (hx2.const_mul (L : ℝ)).mul hpowLm1
  have hLt : HasDerivAt (fun t : ℝ ↦ (L : ℝ) * t) ((L : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (L : ℝ)
  have hD : HasDerivAt D
      ((0 - (L : ℝ) * (1 - x) ^ (L - 1) * (0 - 1)) -
        (((L : ℝ) * 1) * (1 - x) ^ (L - 1) +
          ((L : ℝ) * x) * (((L - 1 : ℕ) : ℝ) * (1 - x) ^ (L - 1 - 1) * (0 - 1)))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hpowL).sub (hLt.mul hpowLm1)
  have hquot : HasDerivAt (fun t ↦ N t / D t) _ x := hN.div hD hDx_pos.ne'
  rw [(hquot.congr_of_eventuallyEq heq).deriv]
  have hsub1 : L - 1 - 1 = L - 2 := by omega
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hpow_rel : (1 - x) ^ (L - 1) = (1 - x) * (1 - x) ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
  have hpow_L : (1 - x) ^ L = (1 - x) ^ 2 * (1 - x) ^ (L - 2) := by
    conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]
    ring
  have hnum_eq :
      (((L : ℝ) * ((2 : ℝ) * x ^ (2 - 1) * 1)) * (1 - x) ^ (L - 1) +
          ((L : ℝ) * x ^ 2) * (((L - 1 : ℕ) : ℝ) * (1 - x) ^ (L - 1 - 1) * (0 - 1))) * D x -
        N x * ((0 - (L : ℝ) * (1 - x) ^ (L - 1) * (0 - 1)) -
          (((L : ℝ) * 1) * (1 - x) ^ (L - 1) +
            ((L : ℝ) * x) * (((L - 1 : ℕ) : ℝ) * (1 - x) ^ (L - 1 - 1) * (0 - 1)))) =
      (L : ℝ) * x * (1 - x) ^ (L - 2) *
        ((- (L : ℝ) * x + x - 2) * (1 - x) ^ L - (L : ℝ) * x - x + 2) := by
    simp only [N, D, hsub1, hcast]
    rw [hpow_rel, hpow_L]
    ring
  rw [hnum_eq]
  have hnum_neg :
      (L : ℝ) * x * (1 - x) ^ (L - 2) *
        ((- (L : ℝ) * x + x - 2) * (1 - x) ^ L - (L : ℝ) * x - x + 2) < 0 :=
    mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hL_pos hx.1) (pow_pos h1x_pos (L - 2)))
      (propAsymAuxFn_numer_neg hL hx)
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero hDx_pos.ne')

/-- **SI Lemma 4**: for $L \ge 2$, `propAsymAuxFn L` is strictly
decreasing on $[0, 1]$. -/
theorem propAsymAuxFn_strictAntiOn {L : ℕ} (hL : 2 ≤ L) :
    StrictAntiOn (propAsymAuxFn L) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (propAsymAuxFn L) (Set.Icc 0 1) := by
    have hfun : propAsymAuxFn L =
        fun x ↦ (L : ℝ) * (1 - x) ^ (L - 1) / propCurvatureWeight L x :=
      funext (propAsymAuxFn_def L)
    rw [hfun]
    exact ContinuousOn.div
      (continuous_const.mul ((continuous_const.sub continuous_id).pow (L - 1))).continuousOn
      (continuous_propCurvatureWeight hL).continuousOn
      fun x hx ↦ (propCurvatureWeight_bounds hL hx).2.ne'
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_propAsymAuxFn_neg hL hx

/-- **Cross-ratio inequality (`supplementary.tex` eq. (32))**: for
$L \ge 2$ and $0 \le p_1 < p_2 \le 1$,
$a_L(p_1)(1 - p_2)^{L-1} \le a_L(p_2)(1 - p_1)^{L-1}$. -/
theorem propAsymAuxFn_cross_le {L : ℕ} (hL : 2 ≤ L) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (hlt : p₁ < p₂) :
    propAsymAuxFn L p₁ * (1 - p₂) ^ (L - 1) ≤ propAsymAuxFn L p₂ * (1 - p₁) ^ (L - 1) := by
  rcases eq_or_lt_of_le hp₂.2 with rfl | hp₂1
  · simp [propAsymAuxFn_one hL, zero_pow (by omega : L - 1 ≠ 0)]
  · rw [propAsymAuxFn_def, propAsymAuxFn_def]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1p₁_pos : 0 < 1 - p₁ := sub_pos.mpr (hlt.trans hp₂1)
    have h1p₂_pos : 0 < 1 - p₂ := sub_pos.mpr hp₂1
    have hf₁_pos := (propCurvatureWeight_bounds hL hp₁).2
    have hf₂_pos := (propCurvatureWeight_bounds hL hp₂).2
    have hf₂_le_f₁ : propCurvatureWeight L p₂ ≤ propCurvatureWeight L p₁ :=
      propCurvatureWeight_antitoneOn hL hp₁ hp₂ hlt.le
    have hdiv : (L : ℝ) / propCurvatureWeight L p₁ ≤ (L : ℝ) / propCurvatureWeight L p₂ := by
      rw [div_eq_mul_one_div (L : ℝ), div_eq_mul_one_div (L : ℝ)]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hf₂_pos hf₂_le_f₁) hL_nn
    calc
      (L : ℝ) * (1 - p₁) ^ (L - 1) / propCurvatureWeight L p₁ * (1 - p₂) ^ (L - 1)
        = ((L : ℝ) / propCurvatureWeight L p₁) *
            ((1 - p₁) ^ (L - 1) * (1 - p₂) ^ (L - 1)) := by ring
      _ ≤ ((L : ℝ) / propCurvatureWeight L p₂) *
            ((1 - p₁) ^ (L - 1) * (1 - p₂) ^ (L - 1)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (L : ℝ) * (1 - p₂) ^ (L - 1) / propCurvatureWeight L p₂ * (1 - p₁) ^ (L - 1) := by
          ring

end ProposerAuxRatio

/-! ### 3. SI Theorem 3: Symmetry and Uniqueness of Interior Proposer Equilibrium -/

section ProposerSymmetryTheorem

/-- Interior proposer first-order stationarity system (`main.tex` eq. (12),
`supplementary.tex` eqs. (24)–(30)) when all proposers make positive offers `s i > 0` and
responders play their interior ESS `p ∈ simplexSet K` (`0 < p i`) with common marginal value
`C = s i * f(p i) > 0`. -/
def IsInteriorProposerStationary (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) : Prop :=
  (∀ i : Fin K, 0 < s i) ∧
    p ∈ simplexSet K ∧
    (∀ i : Fin K, 0 < p i) ∧
    0 < C ∧
    (∀ i : Fin K, s i * symmWeightFn L (p i) = C) ∧
    ∀ i : Fin K,
      ((-1 / propCurvatureWeight L (p i)) / s i -
          ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) *
        ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i = 0

/-- Definitional equality for `IsInteriorProposerStationary`. -/
theorem isInteriorProposerStationary_def (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) :
    IsInteriorProposerStationary K L s p C =
      ((∀ i : Fin K, 0 < s i) ∧
        p ∈ simplexSet K ∧
        (∀ i : Fin K, 0 < p i) ∧
        0 < C ∧
        (∀ i : Fin K, s i * symmWeightFn L (p i) = C) ∧
        ∀ i : Fin K,
          ((-1 / propCurvatureWeight L (p i)) / s i -
              ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) *
            ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i = 0) := rfl

private lemma neg_inv_curv_div_offer_eq {L : ℕ} (hL : 2 ≤ L) {si pi C : ℝ}
    (hpi0 : 0 < pi) (hpi1 : pi ≤ 1) (hC : 0 < C)
    (hrel : si * symmWeightFn L pi = C) :
    (-1 / propCurvatureWeight L pi) / si = (1 / C) * (-pi - propAsymAuxFn L pi) := by
  have hf_pos := (propCurvatureWeight_bounds hL ⟨hpi0.le, hpi1⟩).2
  have hpi_ne : pi ≠ 0 := hpi0.ne'
  have hsymm : symmWeightFn L pi = (1 - (1 - pi) ^ L) / pi := by
    simp [symmWeightFn_def, hpi_ne]
  have hcurv : propCurvatureWeight L pi =
      (1 - (1 - pi) ^ L - (L : ℝ) * pi * (1 - pi) ^ (L - 1)) / pi ^ 2 := by
    simp [propCurvatureWeight_def, hpi_ne]
  have hsi_eq : si = C / ((1 - (1 - pi) ^ L) / pi) := by
    rw [← hrel, hsymm, mul_div_cancel_right₀]
    intro h0
    rw [hsymm, h0, mul_zero] at hrel
    linarith
  rw [propAsymAuxFn_def, hsi_eq, hcurv]
  have hnum_ne : 1 - (1 - pi) ^ L - (L : ℝ) * pi * (1 - pi) ^ (L - 1) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hcurv
    linarith
  have hnum_ne' : 1 - pi * (L : ℝ) * (1 - pi) ^ (L - 1) - (1 - pi) ^ L ≠ 0 := by
    intro h0
    apply hnum_ne
    linarith
  have h1p_ne : 1 - (1 - pi) ^ L ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hsymm
    rw [hsymm, mul_zero] at hrel
    linarith
  field_simp [hC.ne', hpi_ne, hnum_ne, h1p_ne]
  have hinv : (1 - pi * (L : ℝ) * (1 - pi) ^ (L - 1) - (1 - pi) ^ L) *
      (1 - pi * (L : ℝ) * (1 - pi) ^ (L - 1) - (1 - pi) ^ L)⁻¹ = 1 :=
    mul_inv_cancel₀ hnum_ne'
  apply mul_left_cancel₀ hnum_ne'
  linear_combination (-(1 : ℝ) + (1 - pi) ^ L + pi * (L : ℝ) * (1 - pi) ^ (L - 1)) * hinv

private lemma interiorProposerStationary_balanced_eq {K L : ℕ} (hL : 2 ≤ L)
    {s p : Fin K → ℝ} {C : ℝ} (hstat : IsInteriorProposerStationary K L s p C) (i : Fin K) :
    C * (1 + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j)) =
      (1 - p i + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j)) *
        ((L : ℝ) * (1 - p i) ^ (L - 1)) := by
  obtain ⟨_, hp_mem, hp_pos, hC_pos, hrel, hfoc⟩ := hstat
  have hp_le1 : ∀ j : Fin K, p j ≤ 1 := fun j ↦
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hp_mem) j
  have hterm : ∀ j : Fin K,
      (-1 / propCurvatureWeight L (p j)) / s j =
        (1 / C) * (-p j - propAsymAuxFn L (p j)) := fun j ↦
    neg_inv_curv_div_offer_eq hL (hp_pos j) (hp_le1 j) hC_pos (hrel j)
  have hH : ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j =
      (1 / C) * (-1 - ∑ j : Fin K, propAsymAuxFn L (p j)) := by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hp_mem.2]
  have hsum_a : ∑ j : Fin K, propAsymAuxFn L (p j) =
      propAsymAuxFn L (p i) + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hd := hfoc i
  rw [hterm i, hH, hsum_a] at hd
  have h1_add_pos : 0 < 1 + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j) := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j) :=
      Finset.sum_nonneg fun j _ ↦ propAsymAuxFn_nonneg hL ⟨(hp_pos j).le, hp_le1 j⟩
    linarith
  have hmul := congrArg (· * C) hd
  rw [zero_mul] at hmul
  have hlin : (1 - p i + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j)) *
      ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - C * p i = 0 := by
    calc
      (1 - p i + ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j)) *
          ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - C * p i
        = (((1 / C) * (-p i - propAsymAuxFn L (p i)) -
            (1 / C) * (-1 - (propAsymAuxFn L (p i) +
              ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j)))) *
            ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i) * C := by
            field_simp [hC_pos.ne']
            ring
      _ = 0 := hmul
  linarith

/-- **SI Theorem 3**: for $K \ge 2$ proposers and $L \ge 2$
responders, any interior solution $(s, p, C)$ of the proposers' first-order criticality system
under the responders' ESS must be completely symmetric: $p_i = 1/K$ and $s_i = s^*(K, L)$
(`equilibriumOffer K L`, `main.tex` eq. (13)) for every $i \in \mathrm{Fin}\,K$. -/
theorem interiorProposerStationary_symmetric {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s p : Fin K → ℝ} {C : ℝ} (hstat : IsInteriorProposerStationary K L s p C) :
    (∀ i : Fin K, p i = 1 / (K : ℝ)) ∧
      (∀ i : Fin K, s i = equilibriumOffer K L) ∧
      C = equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ)) := by
  have ⟨_, hp_mem, hp_pos, hC_pos, hrel, _⟩ := hstat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hp_le1 : ∀ j : Fin K, p j ≤ 1 := fun j ↦
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hp_mem) j
  have hp_lt1 : ∀ j : Fin K, p j < 1 := by
    intro j
    obtain ⟨k, hkj⟩ : ∃ k : Fin K, k ≠ j := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
    have hpair : p j + p k ≤ ∑ m, p m := by
      rw [← Finset.sum_pair hkj.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hp_mem.1 m
    linarith [hp_mem.2, hp_pos k]
  have hp_eq : ∀ i j : Fin K, p i = p j := by
    suffices h_no_lt : ∀ i j : Fin K, ¬ p i < p j by
      intro i j
      rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
      · exact absurd hlt (h_no_lt i j)
      · exact heq
      · exact absurd hgt (h_no_lt j i)
    intro i j hlt
    have hij : i ≠ j := fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)
    let E := (Finset.univ.erase i).erase j
    let A := ∑ k ∈ E, propAsymAuxFn L (p k)
    let a₁ := propAsymAuxFn L (p i)
    let a₂ := propAsymAuxFn L (p j)
    have hA_nn : 0 ≤ A :=
      Finset.sum_nonneg fun k _ ↦ propAsymAuxFn_nonneg hL ⟨(hp_pos k).le, hp_le1 k⟩
    have ha₂_nn : 0 ≤ a₂ := propAsymAuxFn_nonneg hL ⟨(hp_pos j).le, hp_le1 j⟩
    have ha_gt : a₂ < a₁ :=
      propAsymAuxFn_strictAntiOn hL ⟨(hp_pos i).le, hp_le1 i⟩ ⟨(hp_pos j).le, hp_le1 j⟩ hlt
    have hsum_i : ∑ k ∈ Finset.univ.erase i, propAsymAuxFn L (p k) = a₂ + A := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ propAsymAuxFn L (p k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hsum_j : ∑ k ∈ Finset.univ.erase j, propAsymAuxFn L (p k) = a₁ + A := by
      have hcomm : (Finset.univ.erase j).erase i = E := by
        ext k; simp only [E, Finset.mem_erase]; tauto
      rw [← Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ propAsymAuxFn L (p k))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), hcomm]
    have hbal_i := interiorProposerStationary_balanced_eq hL hstat i
    have hbal_j := interiorProposerStationary_balanced_eq hL hstat j
    rw [hsum_i] at hbal_i
    rw [hsum_j] at hbal_j
    have hcross_eq :
        (1 + A + a₁) * ((1 - p i + A) * (1 - p i) ^ (L - 1) + a₂ * (1 - p i) ^ (L - 1)) =
        (1 + A + a₂) * ((1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1)) := by
      have h1 : (1 + A + a₁) * ((1 - p i + A) * (1 - p i) ^ (L - 1) + a₂ * (1 - p i) ^ (L - 1)) =
          (C * (1 + A + a₂) * (1 + A + a₁)) / (L : ℝ) := by
        calc
          (1 + A + a₁) * ((1 - p i + A) * (1 - p i) ^ (L - 1) + a₂ * (1 - p i) ^ (L - 1))
            = (1 + A + a₁) *
                ((1 - p i + (a₂ + A)) * ((L : ℝ) * (1 - p i) ^ (L - 1)) / (L : ℝ)) := by
                have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
                field_simp [hL_ne]; ring
          _ = (1 + A + a₁) * (C * (1 + (a₂ + A)) / (L : ℝ)) := by rw [← hbal_i]
          _ = (C * (1 + A + a₂) * (1 + A + a₁)) / (L : ℝ) := by ring
      have h2 : (1 + A + a₂) * ((1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1)) =
          (C * (1 + A + a₂) * (1 + A + a₁)) / (L : ℝ) := by
        calc
          (1 + A + a₂) * ((1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1))
            = (1 + A + a₂) *
                ((1 - p j + (a₁ + A)) * ((L : ℝ) * (1 - p j) ^ (L - 1)) / (L : ℝ)) := by
                have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
                field_simp [hL_ne]; ring
          _ = (1 + A + a₂) * (C * (1 + (a₁ + A)) / (L : ℝ)) := by rw [← hbal_j]
          _ = (C * (1 + A + a₂) * (1 + A + a₁)) / (L : ℝ) := by ring
      linarith
    have hpow_gt : (1 - p j) ^ (L - 1) < (1 - p i) ^ (L - 1) :=
      pow_lt_pow_left₀ (sub_lt_sub_left hlt 1) (sub_nonneg.mpr (hp_le1 j)) (by omega : L - 1 ≠ 0)
    have hterm1_gt :
        (1 - p j + A) * (1 - p j) ^ (L - 1) < (1 - p i + A) * (1 - p i) ^ (L - 1) :=
      mul_lt_mul'' (by linarith) hpow_gt (by linarith [hp_le1 j])
        (pow_nonneg (sub_nonneg.mpr (hp_le1 j)) _)
    have hterm2_ge : a₁ * (1 - p j) ^ (L - 1) ≤ a₂ * (1 - p i) ^ (L - 1) :=
      propAsymAuxFn_cross_le hL ⟨(hp_pos i).le, hp_le1 i⟩ ⟨(hp_pos j).le, hp_le1 j⟩ hlt
    have hbr_gt :
        (1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1) <
        (1 - p i + A) * (1 - p i) ^ (L - 1) + a₂ * (1 - p i) ^ (L - 1) := by linarith
    have hfac_gt : 1 + A + a₂ < 1 + A + a₁ := by linarith
    have hbr_nn :
        0 ≤ (1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1) := by
      have h1pj : 0 ≤ 1 - p j := sub_nonneg.mpr (hp_le1 j)
      have ha₁_nn : 0 ≤ a₁ := propAsymAuxFn_nonneg hL ⟨(hp_pos i).le, hp_le1 i⟩
      positivity
    have hprod_gt :
        (1 + A + a₂) * ((1 - p j + A) * (1 - p j) ^ (L - 1) + a₁ * (1 - p j) ^ (L - 1)) <
        (1 + A + a₁) * ((1 - p i + A) * (1 - p i) ^ (L - 1) + a₂ * (1 - p i) ^ (L - 1)) :=
      mul_lt_mul'' hfac_gt hbr_gt (by positivity) hbr_nn
    linarith
  have hp_val : ∀ i : Fin K, p i = 1 / (K : ℝ) := by
    intro i
    have hsum : ∑ j : Fin K, p j = (K : ℝ) * p i := by
      simp_rw [hp_eq _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hp_mem.2] at hsum
    rw [eq_div_iff hK_pos.ne', mul_comm]
    exact hsum.symm
  have hs_val : ∀ i : Fin K, s i = equilibriumOffer K L := by
    intro i
    have hbal := interiorProposerStationary_balanced_eq hL hstat i
    have hcard : (Finset.univ.erase i).card = K - 1 := by
      have h := Finset.card_erase_add_one (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    have hsum_a : ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j) =
        ((K : ℝ) - 1) * propAsymAuxFn L (1 / (K : ℝ)) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i, propAsymAuxFn L (p j) =
          ∑ _j ∈ Finset.univ.erase i, propAsymAuxFn L (1 / (K : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hp_val j]
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K),
        Nat.cast_one]
    rw [hp_val i, hsum_a, ← hrel i, hp_val i, propAsymAuxFn_def] at hbal
    have h1K_mem : 1 / (K : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))⟩
    have hf_pos := (propCurvatureWeight_bounds hL h1K_mem).2
    have hsymm_pos := (symmWeightFn_bounds hL h1K_mem).2.2
    have h1_sub : 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / (K : ℝ) := by field_simp [hK_pos.ne']
    have hsymm_eq : symmWeightFn L (1 / (K : ℝ)) =
        ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L) / (K : ℝ) ^ (L - 1) := by
      rw [symmWeightFn_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)),
        h1_sub, div_pow]
      have hKL : (K : ℝ) ^ L = (K : ℝ) * (K : ℝ) ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
      have hKL2 : (K : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
      field_simp [hK_pos.ne', hKL2]
      rw [hKL]
      ring
    have hcurv_eq : propCurvatureWeight L (1 / (K : ℝ)) =
        ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) /
          (K : ℝ) ^ (L - 2) := by
      rw [propCurvatureWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)),
        h1_sub, div_pow, div_pow]
      have hKL : (K : ℝ) ^ L = (K : ℝ) ^ 2 * (K : ℝ) ^ (L - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L), pow_add]
        ring
      have hKL1 : (K : ℝ) ^ (L - 1) = (K : ℝ) * (K : ℝ) ^ (L - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L),
          show L - 2 + 2 - 1 = (L - 2) + 1 by omega, pow_succ']
      have hKL2 : (K : ℝ) ^ (L - 2) ≠ 0 := pow_ne_zero _ hK_pos.ne'
      field_simp [hK_pos.ne', hKL2]
      rw [hKL, hKL1]
      ring
    rw [h1_sub, div_pow, hsymm_eq, hcurv_eq] at hbal
    rw [equilibriumOffer_def]
    have hKm1L : ((K : ℝ) - 1) ^ L = ((K : ℝ) - 1) * ((K : ℝ) - 1) ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
    have hden_eq :
        (K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) * (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ)) =
        (K : ℝ) *
          ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) +
          ((K : ℝ) - 1) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) := by
      have hKL1 : (K : ℝ) ^ (L + 1) = (K : ℝ) ^ 2 * (K : ℝ) ^ (L - 1) := by
        conv_lhs => rw [show L + 1 = 2 + (L - 1) by omega]
        rw [pow_add]
      have hKL : (K : ℝ) ^ L = (K : ℝ) * (K : ℝ) ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
      rw [hKL1, hKL, hKm1L]
      ring
    have hcurv_num_pos :
        0 < (K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) := by
      have hpos := div_pos_iff.mp (hcurv_eq ▸ hf_pos)
      rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exfalso; linarith [pow_pos hK_pos (L - 2)]
    have hsymm_num_pos : 0 < (K : ℝ) ^ L - ((K : ℝ) - 1) ^ L := by
      have hpos := div_pos_iff.mp (hsymm_eq ▸ hsymm_pos)
      rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exfalso; linarith [pow_pos hK_pos (L - 1)]
    have hden_pos :
        0 < (K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) * (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ)) := by
      rw [hden_eq]
      have h1 : 1 ≤ (K : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      positivity
    have hKL_rel : (K : ℝ) ^ (L - 1) = (K : ℝ) * (K : ℝ) ^ (L - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L),
        show L - 2 + 2 - 1 = (L - 2) + 1 by omega, pow_succ']
    have hKL2_ne : (K : ℝ) ^ (L - 2) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hKL1_ne : (K : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    field_simp [hK_pos.ne', hKL2_ne, hKL1_ne, hcurv_num_pos.ne', hsymm_num_pos.ne', hden_pos.ne']
      at hbal ⊢
    rw [hKL_rel] at hbal
    have h_ident :
        s i * ((K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L)) *
          ((K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) * (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ)))) =
        ((K : ℝ) - 1) ^ L * (L : ℝ) *
          ((K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L))) := by
      have h_lhs :
          s i * ((K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L)) *
            ((K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) *
              (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ)))) =
          s i * (K : ℝ) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L) *
            ((K : ℝ) * (K : ℝ) ^ (L - 2) *
              ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) +
              ((K : ℝ) - 1) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) * (K : ℝ) ^ (L - 2)) := by
        rw [hden_eq]; ring
      have h_rhs :
          ((K : ℝ) - 1) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) *
            ((K : ℝ) * (K : ℝ) ^ (L - 2) *
              ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) +
              (K : ℝ) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) * (K : ℝ) ^ (L - 2)) =
          ((K : ℝ) - 1) ^ L * (L : ℝ) *
            ((K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L))) := by
        have h_poly :
            ((K : ℝ) - 1) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) *
              ((K : ℝ) * (K : ℝ) ^ (L - 2) *
                ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) +
                (K : ℝ) * (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1) * (K : ℝ) ^ (L - 2)) =
            (((K : ℝ) - 1) * ((K : ℝ) - 1) ^ (L - 1)) * (L : ℝ) *
              ((K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L))) := by ring
        rw [h_poly, ← hKm1L]
      rw [h_lhs, hbal, h_rhs]
    have hfac_ne :
        (K : ℝ) * ((K : ℝ) ^ (L - 2) * ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L)) ≠ 0 :=
      mul_ne_zero hK_pos.ne' (mul_ne_zero hKL2_ne hsymm_num_pos.ne')
    rw [equilibriumOfferDenom_def, eq_div_iff hden_pos.ne']
    exact mul_left_cancel₀ hfac_ne (by linear_combination h_ident)
  refine ⟨hp_val, hs_val, ?_⟩
  rw [← hrel ⟨0, by omega⟩, hs_val ⟨0, by omega⟩, hp_val ⟨0, by omega⟩]

/-- **Existence witness for SI Theorem 3**: for all $K \ge 2$ and $L \ge 2$, the symmetric closed
form $s_i = s^*(K, L)$ (`equilibriumOffer K L`), $p_i = 1 / K$, $C = s^*(K, L)\, f(1 / K)$ satisfies
`IsInteriorProposerStationary`. -/
theorem isInteriorProposerStationary_equilibriumOffer {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    IsInteriorProposerStationary K L (fun _ ↦ equilibriumOffer K L) (fun _ ↦ 1 / (K : ℝ))
      (equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hs_mem := equilibriumOffer_mem_Ioo hK hL
  have hp0_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have hp0_Icc : 1 / (K : ℝ) ∈ Set.Icc 0 1 :=
    ⟨hp0_pos.le, (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))⟩
  have hp_mem : (fun _ : Fin K ↦ 1 / (K : ℝ)) ∈ simplexSet K := by
    refine ⟨fun _ ↦ hp0_pos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hK_pos.ne']
  have hsymm_pos := (symmWeightFn_bounds hL hp0_Icc).2.2
  have hf_pos := (propCurvatureWeight_bounds hL hp0_Icc).2
  set sStar := equilibriumOffer K L
  set p0 : ℝ := 1 / (K : ℝ)
  set C0 : ℝ := sStar * symmWeightFn L p0
  have hC0_pos : 0 < C0 := mul_pos hs_mem.1 hsymm_pos
  refine ⟨fun _ ↦ hs_mem.1, hp_mem, fun _ ↦ hp0_pos, hC0_pos, fun _ ↦ rfl, fun i ↦ ?_⟩
  have hterm : (-1 / propCurvatureWeight L p0) / sStar =
      (1 / C0) * (-p0 - propAsymAuxFn L p0) :=
    neg_inv_curv_div_offer_eq hL hp0_pos hp0_Icc.2 hC0_pos rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hterm]
  have h1_sub : 1 - p0 = ((K : ℝ) - 1) / (K : ℝ) := by dsimp [p0]; field_simp [hK_pos.ne']
  have hsymm_eq : symmWeightFn L p0 =
      ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L) / (K : ℝ) ^ (L - 1) := by
    rw [symmWeightFn_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp0_pos.ne'), h1_sub, div_pow]
    have hKL : (K : ℝ) ^ L = (K : ℝ) * (K : ℝ) ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
    have hKL1 : (K : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    dsimp [p0]
    field_simp [hK_pos.ne', hKL1]
    rw [hKL]; ring
  have hcurv_eq : propCurvatureWeight L p0 =
      ((K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)) /
        (K : ℝ) ^ (L - 2) := by
    rw [propCurvatureWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp0_pos.ne'),
      h1_sub, div_pow, div_pow]
    have hKL : (K : ℝ) ^ L = (K : ℝ) ^ 2 * (K : ℝ) ^ (L - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L), pow_add]
      ring
    have hKL1 : (K : ℝ) ^ (L - 1) = (K : ℝ) * (K : ℝ) ^ (L - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L),
        show L - 2 + 2 - 1 = (L - 2) + 1 by omega, pow_succ']
    have hKL2 : (K : ℝ) ^ (L - 2) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    dsimp [p0]
    field_simp [hK_pos.ne', hKL2]
    rw [hKL, hKL1]; ring
  set X : ℝ := (K : ℝ) ^ L - ((K : ℝ) - 1) ^ L - (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)
  set Y : ℝ := (L : ℝ) * ((K : ℝ) - 1) ^ (L - 1)
  have hX_pos : 0 < X := by
    rcases div_pos_iff.mp (hcurv_eq ▸ hf_pos) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso; linarith [pow_pos hK_pos (L - 2)]
  have hKL_rel : (K : ℝ) ^ (L - 1) = (K : ℝ) * (K : ℝ) ^ (L - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ L),
      show L - 2 + 2 - 1 = (L - 2) + 1 by omega, pow_succ']
  have ha_eq : propAsymAuxFn L p0 = Y / ((K : ℝ) * X) := by
    rw [propAsymAuxFn_def, h1_sub, div_pow, hcurv_eq]
    have hKL2_ne : (K : ℝ) ^ (L - 2) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hKL1_ne : (K : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    field_simp [hK_pos.ne', hKL2_ne, hKL1_ne, hX_pos.ne']
    rw [hKL_rel]; ring
  have hKm1L : ((K : ℝ) - 1) ^ L = ((K : ℝ) - 1) * ((K : ℝ) - 1) ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
  have hden_eq : equilibriumOfferDenom K L = (K : ℝ) * X + ((K : ℝ) - 1) * Y := by
    rw [equilibriumOfferDenom_def]
    dsimp only [X, Y]
    have hKL1 : (K : ℝ) ^ (L + 1) = (K : ℝ) ^ 2 * (K : ℝ) ^ (L - 1) := by
      conv_lhs => rw [show L + 1 = 2 + (L - 1) by omega, pow_add]
    have hKL : (K : ℝ) ^ L = (K : ℝ) * (K : ℝ) ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
    rw [hKL1, hKL, hKm1L]; ring
  have hsStar_eq : sStar = ((K : ℝ) - 1) * Y / ((K : ℝ) * X + ((K : ℝ) - 1) * Y) := by
    dsimp only [sStar, Y]
    rw [equilibriumOffer_def, hden_eq, hKm1L]
    congr 1; ring
  have hden_pos : 0 < (K : ℝ) * X + ((K : ℝ) - 1) * Y := hden_eq ▸ equilibriumOfferDenom_pos hK hL
  have hXY_eq : (K : ℝ) ^ L - ((K : ℝ) - 1) ^ L = X + Y := by dsimp [X, Y]; ring
  have hC0_eq : C0 = ((K : ℝ) - 1) * Y * (X + Y) /
      (((K : ℝ) * X + ((K : ℝ) - 1) * Y) * (K : ℝ) ^ (L - 1)) := by
    dsimp only [C0]
    rw [hsStar_eq, hsymm_eq, hXY_eq, div_mul_div_comm]
  have hLpow_eq : (L : ℝ) * (1 - p0) ^ (L - 1) = Y / (K : ℝ) ^ (L - 1) := by
    rw [h1_sub, div_pow]; dsimp [Y]; ring
  have hKL1_ne : (K : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  apply mul_right_cancel₀ hC0_pos.ne'
  rw [zero_mul, sub_mul, show ((1 / C0) * (-p0 - propAsymAuxFn L p0) -
      (K : ℝ) * ((1 / C0) * (-p0 - propAsymAuxFn L p0))) *
      ((L : ℝ) * (1 - p0) ^ (L - 1) - C0) * C0 =
      ((K : ℝ) - 1) * (p0 + propAsymAuxFn L p0) * ((L : ℝ) * (1 - p0) ^ (L - 1) - C0) by
    field_simp [hC0_pos.ne']; ring]
  rw [ha_eq, hLpow_eq, hC0_eq]
  dsimp only [p0]
  field_simp [hK_pos.ne', hX_pos.ne', hden_pos.ne', hKL1_ne]
  ring

/-- **Exact characterization of `IsInteriorProposerStationary`**: for $K \ge 2$ and $L \ge 2$,
$(s, p, C)$ solves the interior proposer stationarity system if and only if it equals the symmetric
equilibrium triple $(s^*(K, L), 1 / K, s^*(K, L)\, f(1 / K))$. -/
theorem isInteriorProposerStationary_iff {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s p : Fin K → ℝ} {C : ℝ} :
    IsInteriorProposerStationary K L s p C ↔
      s = (fun _ ↦ equilibriumOffer K L) ∧
        p = (fun _ ↦ 1 / (K : ℝ)) ∧
        C = equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ)) := by
  constructor
  · intro hstat
    obtain ⟨hp, hs, hC⟩ := interiorProposerStationary_symmetric hK hL hstat
    exact ⟨funext hs, funext hp, hC⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact isInteriorProposerStationary_equilibriumOffer hK hL

end ProposerSymmetryTheorem

/-! ### 4. SI Proposition 1: Negative Second Derivative at Equilibrium -/

section ProposerSecondDerivative

/-- Derivative $f_L'(x) = -\sum_{n=1}^{L-2} n(n+1)(1 - x)^{n-1}$ of `propCurvatureWeight L`. -/
noncomputable def propCurvatureWeightDeriv (L : ℕ) (x : ℝ) : ℝ :=
  -∑ n ∈ Finset.range (L - 1), (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (1 - x) ^ (n - 1)

/-- Definitional equality for `propCurvatureWeightDeriv`. -/
theorem propCurvatureWeightDeriv_def (L : ℕ) (x : ℝ) :
    propCurvatureWeightDeriv L x =
      -∑ n ∈ Finset.range (L - 1), (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (1 - x) ^ (n - 1) := rfl

/-- Non-positivity $f_L'(x) \le 0$ for all $x \in [0, 1]$ (`supplementary.tex` line 495). -/
theorem propCurvatureWeightDeriv_nonpos (L : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    propCurvatureWeightDeriv L x ≤ 0 := by
  rw [propCurvatureWeightDeriv, neg_nonpos]
  exact Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hx.2) _)

/-- Exact second derivative $\frac{\partial^2 \Pi_{P,i}}{\partial s_i^2}$ (`supplementary.tex`
eqs. (33)–(36)) computed via implicit differentiation of
$s_j f(p_j) = C$ and $\sum_{j=0}^{K-1} p_j = 1$. -/
noncomputable def proposerSecondDerivAt (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) (i : Fin K) : ℝ :=
  let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
  let g' : Fin K → ℝ := fun j ↦
    propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2
  let H : ℝ := ∑ j : Fin K, g j / s j
  let dC_dsi : ℝ := (1 / H) * (g i * C / s i ^ 2)
  let dpi_dsi : ℝ := (g i / s i) * dC_dsi - g i * C / s i ^ 2
  let dpj_dsi : Fin K → ℝ := fun j ↦ (g j / s j) * dC_dsi
  let dfi_dsi : ℝ :=
    -(∑ j ∈ Finset.univ.erase i,
        (g' j / s j) * dpj_dsi j * ((L : ℝ) * (1 - p i) ^ (L - 1) - C)) -
      (∑ j ∈ Finset.univ.erase i,
        (g j / s j) *
          (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) * dpi_dsi - dC_dsi)) -
      dpi_dsi
  (g i * C / (s i ^ 2 * H)) * dfi_dsi

/-- Definitional equality for `proposerSecondDerivAt`. -/
theorem proposerSecondDerivAt_def (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) (i : Fin K) :
    proposerSecondDerivAt K L s p C i =
      let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
      let g' : Fin K → ℝ := fun j ↦
        propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2
      let H : ℝ := ∑ j : Fin K, g j / s j
      let dC_dsi : ℝ := (1 / H) * (g i * C / s i ^ 2)
      let dpi_dsi : ℝ := (g i / s i) * dC_dsi - g i * C / s i ^ 2
      let dpj_dsi : Fin K → ℝ := fun j ↦ (g j / s j) * dC_dsi
      let dfi_dsi : ℝ :=
        -(∑ j ∈ Finset.univ.erase i,
            (g' j / s j) * dpj_dsi j * ((L : ℝ) * (1 - p i) ^ (L - 1) - C)) -
          (∑ j ∈ Finset.univ.erase i,
            (g j / s j) *
              (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) * dpi_dsi - dC_dsi)) -
          dpi_dsi
      (g i * C / (s i ^ 2 * H)) * dfi_dsi := rfl

/-- **SI Proposition 1**: for all $K \ge 2$ proposers and $L \ge 2$
responders, the second derivative $\partial^2 \Pi_{P,i} / \partial s_i^2$ at the symmetric
equilibrium $s_j = s^*(K, L)$, $p_j = 1/K$, $C = s^*(K, L) f(1/K)$ is strictly negative for
every proposer $i \in \mathrm{Fin}\,K$. -/
theorem proposerSecondDerivAt_neg_of_symmetric_equilibrium {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s p : Fin K → ℝ} {C : ℝ} (hstat : IsInteriorProposerStationary K L s p C) (i : Fin K) :
    proposerSecondDerivAt K L s p C i < 0 := by
  obtain ⟨hs_pos, hp_mem, hp_pos, hC_pos, _, hfoc⟩ := hstat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hp_le1 : ∀ j : Fin K, p j ≤ 1 := fun j ↦
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hp_mem) j
  have hf_pos : ∀ j : Fin K, 0 < propCurvatureWeight L (p j) := fun j ↦
    (propCurvatureWeight_bounds hL ⟨(hp_pos j).le, hp_le1 j⟩).2
  have hg_neg : ∀ j : Fin K, -1 / propCurvatureWeight L (p j) < 0 := fun j ↦
    div_neg_of_neg_of_pos (by norm_num) (hf_pos j)
  have hg'_nonpos : ∀ j : Fin K,
      propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2 ≤ 0 := fun j ↦
    div_nonpos_of_nonpos_of_nonneg
      (propCurvatureWeightDeriv_nonpos L ⟨(hp_pos j).le, hp_le1 j⟩) (sq_nonneg _)
  have hH_neg : ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j < 0 :=
    Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs_pos j))
      ⟨i, Finset.mem_univ i⟩
  have hdC_pos : 0 < (1 / ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) *
      ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2) := by
    have h1 : 1 / ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j < 0 :=
      one_div_neg.mpr hH_neg
    have h2 : (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hg_neg i) hC_pos)
        (sq_pos_of_ne_zero (hs_pos i).ne')
    exact mul_pos_of_neg_of_neg h1 h2
  have hdiff_i_neg :
      (-1 / propCurvatureWeight L (p i)) / s i -
        ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j > 0 := by
    obtain ⟨k, hki⟩ : ∃ k : Fin K, k ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ (-1 / propCurvatureWeight L (p j)) / s j) (Finset.mem_univ i)
    have hsum_erase_neg :
        ∑ j ∈ Finset.univ.erase i, (-1 / propCurvatureWeight L (p j)) / s j < 0 :=
      Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs_pos j))
        ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    linarith
  have hdpi_pos :
      0 < ((-1 / propCurvatureWeight L (p i)) / s i) *
        ((1 / ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) *
          ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) -
        (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2 := by
    have h2 : (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hg_neg i) hC_pos)
        (sq_pos_of_ne_zero (hs_pos i).ne')
    set H : ℝ := ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j
    have hH_ne : H ≠ 0 := hH_neg.ne
    have hfac :
        ((-1 / propCurvatureWeight L (p i)) / s i) *
            ((1 / H) * ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) -
            (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2 =
          ((((-1 / propCurvatureWeight L (p i)) / s i - H) * (1 / H)) *
            ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) := by
      set a := (-1 / propCurvatureWeight L (p i)) / s i
      set b := (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2
      calc
        a * ((1 / H) * b) - b
          = (a * (1 / H) - 1) * b := by ring
        _ = (a * (1 / H) - H * (1 / H)) * b := by rw [mul_one_div_cancel hH_ne]
        _ = ((a - H) * (1 / H)) * b := by ring
    rw [hfac]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hdiff_i_neg (one_div_neg.mpr hH_neg)) h2
  have hLC_pos : 0 < (L : ℝ) * (1 - p i) ^ (L - 1) - C := by
    have hd := hfoc i
    have hmul_pos : 0 < ((-1 / propCurvatureWeight L (p i)) / s i -
        ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) *
        ((L : ℝ) * (1 - p i) ^ (L - 1) - C) := by linarith [hp_pos i]
    exact (mul_pos_iff_of_pos_left hdiff_i_neg).mp hmul_pos
  have hsum1_nonneg :
      0 ≤ ∑ j ∈ Finset.univ.erase i,
        ((propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2) / s j) *
          (((-1 / propCurvatureWeight L (p j)) / s j) *
            ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
              ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2))) *
          ((L : ℝ) * (1 - p i) ^ (L - 1) - C) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have h1 : (propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2) / s j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hg'_nonpos j) (hs_pos j).le
    have h2 : ((-1 / propCurvatureWeight L (p j)) / s j) *
        ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
          ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_neg_of_neg_of_pos (hg_neg j) (hs_pos j)).le hdC_pos.le
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) hLC_pos.le
  have hsum2_nonneg :
      0 ≤ ∑ j ∈ Finset.univ.erase i,
        ((-1 / propCurvatureWeight L (p j)) / s j) *
          (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) *
            (((-1 / propCurvatureWeight L (p i)) / s i) *
              ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
                ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) -
              (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2) -
            ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
              ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have h1 : (-1 / propCurvatureWeight L (p j)) / s j ≤ 0 :=
      (div_neg_of_neg_of_pos (hg_neg j) (hs_pos j)).le
    have hpow_nn : 0 ≤ (1 - p i) ^ (L - 2) := pow_nonneg (sub_nonneg.mpr (hp_le1 i)) _
    have h2 : -(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) *
        (((-1 / propCurvatureWeight L (p i)) / s i) *
          ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
            ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) -
          (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2) -
        ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
          ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) ≤ 0 := by
      have hterm1 : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) *
          (((-1 / propCurvatureWeight L (p i)) / s i) *
            ((1 / ∑ m : Fin K, (-1 / propCurvatureWeight L (p m)) / s m) *
              ((-1 / propCurvatureWeight L (p i)) * C / s i ^ 2)) -
            (-1 / propCurvatureWeight L (p i)) * C / s i ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hL_pos.le hLm1_nn) hpow_nn) hdpi_pos.le
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hpre_pos :
      0 < (-1 / propCurvatureWeight L (p i)) * C / (s i ^ 2 *
        ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j) := by
    have hnum : (-1 / propCurvatureWeight L (p i)) * C < 0 :=
      mul_neg_of_neg_of_pos (hg_neg i) hC_pos
    have hden : s i ^ 2 * ∑ j : Fin K, (-1 / propCurvatureWeight L (p j)) / s j < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hs_pos i).ne') hH_neg
    exact div_pos_of_neg_of_neg hnum hden
  dsimp only [proposerSecondDerivAt]
  exact mul_neg_of_pos_of_neg hpre_pos (by linarith)

/-- **Unconditional SI Proposition 1 at `equilibriumOffer K L`**: for all $K \ge 2$ and $L \ge 2$,
`proposerSecondDerivAt` evaluated at the symmetric closed-form equilibrium
$s_j = s^*(K, L)$, $p_j = 1 / K$, $C = s^*(K, L)\, f(1 / K)$ is strictly negative. -/
theorem proposerSecondDerivAt_equilibriumOffer_neg {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (i : Fin K) :
    proposerSecondDerivAt K L (fun _ ↦ equilibriumOffer K L) (fun _ ↦ 1 / (K : ℝ))
      (equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ))) i < 0 :=
  proposerSecondDerivAt_neg_of_symmetric_equilibrium hK hL
    (isInteriorProposerStationary_equilibriumOffer hK hL) i

/-- Exact derivative `HasDerivAt (symmWeightFn L) (-propCurvatureWeight L x) x` for $L \ge 2$ and
all $x \in \mathbb{R}$ (`supplementary.tex` eq. (25)). -/
theorem hasDerivAt_symmWeightFn {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    HasDerivAt (symmWeightFn L) (-propCurvatureWeight L x) x := by
  have hfun : symmWeightFn L = fun t ↦ ∑ j ∈ Finset.range L, (1 - t) ^ j :=
    funext (symmWeightFn_eq_sum_range L)
  have hsum : HasDerivAt (fun t ↦ ∑ j ∈ Finset.range L, (1 - t) ^ j)
      (∑ j ∈ Finset.range L, (j : ℝ) * (1 - x) ^ (j - 1) * (0 - 1)) x :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).fun_pow j
  rw [hfun]
  refine hsum.congr_deriv ?_
  conv_lhs => rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [propCurvatureWeight_eq_sum_range hL x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Pointwise `deriv` formula `deriv (symmWeightFn L) x = -propCurvatureWeight L x` for
$L \ge 2$. -/
theorem deriv_symmWeightFn {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    deriv (symmWeightFn L) x = -propCurvatureWeight L x :=
  (hasDerivAt_symmWeightFn hL x).deriv

/-- Exact derivative `HasDerivAt (propCurvatureWeight L) (propCurvatureWeightDeriv L x) x` for
$L \ge 2$ and all $x \in \mathbb{R}$ (`supplementary.tex` line 495). -/
theorem hasDerivAt_propCurvatureWeight {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    HasDerivAt (propCurvatureWeight L) (propCurvatureWeightDeriv L x) x := by
  have hfun : propCurvatureWeight L =
      fun t ↦ ∑ n ∈ Finset.range (L - 1), ((n + 1 : ℕ) : ℝ) * (1 - t) ^ n :=
    funext (propCurvatureWeight_eq_sum_range hL)
  have hsum : HasDerivAt
      (fun t ↦ ∑ n ∈ Finset.range (L - 1), ((n + 1 : ℕ) : ℝ) * (1 - t) ^ n)
      (∑ n ∈ Finset.range (L - 1),
        ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * (1 - x) ^ (n - 1) * (0 - 1))) x :=
    HasDerivAt.fun_sum fun n _ ↦
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).fun_pow n).const_mul ((n + 1 : ℕ) : ℝ)
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [propCurvatureWeightDeriv_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Pointwise `deriv` formula `deriv (propCurvatureWeight L) x = propCurvatureWeightDeriv L x` for
$L \ge 2$. -/
theorem deriv_propCurvatureWeight {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    deriv (propCurvatureWeight L) x = propCurvatureWeightDeriv L x :=
  (hasDerivAt_propCurvatureWeight hL x).deriv

/-- Inverse-function derivative of `clampedInvSymmWeight L` on the interior $(1, L)$:
`(f⁻¹)'(y) = -1 / f_L(f⁻¹(y))` (`supplementary.tex` eq. (25)). -/
theorem hasDerivAt_clampedInvSymmWeight {L : ℕ} (hL : 2 ≤ L) {y : ℝ}
    (hy : y ∈ Set.Ioo 1 (L : ℝ)) :
    HasDerivAt (clampedInvSymmWeight L)
      (-1 / propCurvatureWeight L (clampedInvSymmWeight L y)) y := by
  set p := clampedInvSymmWeight L y
  obtain ⟨hp_mem, _⟩ := clampedInvSymmWeight_spec hL hy.1.le hy.2.le
  have hcont : ContinuousAt (clampedInvSymmWeight L) y :=
    (clampedInvSymmWeight_continuousOn hL).continuousAt (Ici_mem_nhds hy.1)
  have hf : HasDerivAt (symmWeightFn L) (-propCurvatureWeight L p) p :=
    hasDerivAt_symmWeightFn hL p
  have hf_pos := (propCurvatureWeight_bounds hL hp_mem).2
  have hfg : ∀ᶠ z in nhds y, symmWeightFn L (clampedInvSymmWeight L z) = z := by
    filter_upwards [isOpen_Ioo.eventually_mem hy] with z hz
    exact (clampedInvSymmWeight_spec hL hz.1.le hz.2.le).2
  have hinv := HasDerivAt.of_local_left_inverse hcont hf (neg_ne_zero.mpr hf_pos.ne') hfg
  exact hinv.congr_deriv (by ring)


end ProposerSecondDerivative

end Papers.arxiv_2408_02410
