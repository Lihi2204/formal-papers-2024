module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import PaperLib.Optimization.FirstOrder.ConditionalGradient.SimplexBall

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Extremal Ratios of Differences of Means (`arXiv:2405.11947`)

Core definitions and elementary evaluation API on top of `Real.powerMean` and
`Optimization.unitSimplex` for the paper *The extremal values of the ratio of differences of power
mean, arithmetic mean, and geometric mean* by Yagub N. Aliyev (`arXiv:2405.11947`,
`impan-article-2020Train.tex`).

## Main declarations

- `Papers.arxiv_2405_11947.arithMean`, `geomMean`, `harmMean`, `quadMean`, `meanRatio`:
  canonical specializations of `Real.powerMean` and the target ratio
  `(A_n - G_n) / (P_α - G_n)`.
- `Papers.arxiv_2405_11947.qFun`, `twoPointTuple`: auxiliary ratio `q(x_1, ..., x_n)` on the
  canonical unit simplex `Optimization.unitSimplex (Fin n)` and two-value parametrization
  `(x, ..., x, 1 - (n - 1) x)`.
- `Papers.arxiv_2405_11947.gCurve`, `pCurve`, `fCurve`, `sMap`, `uFun`, `vFun`, `wFun`:
  one-variable functions `g(x)`, `p(x)`, `f(x)`, `s(x)`, `U(x)`, `V(x)`, and `W(x)`.
- `Papers.arxiv_2405_11947.nu1`, `nu2`, `nu3`, `nu4`, `omega1`, `omega2`, `omega3`, `omega4`:
  extremal values `ν_i` of `f` on the open subintervals and corresponding extremal bounds `ω_i`.

## Source correspondence

- `impan-article-2020Train.tex`, Section 1 (lines 135–148) and
  Section 3 (lines 266–328, 489–502).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped ENNReal

namespace Real

/-- Generalized power mean `M_p(x)` of order `p : EReal` for `x : Fin n → ℝ` (`0 < n`). -/
noncomputable def powerMean (p : EReal) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  match p with
  | ⊥ => Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  | ⊤ => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  | (r : ℝ) =>
    if r = 0 then (∏ i : Fin n, x i) ^ (1 / (n : ℝ))
    else if r < 0 ∧ ∃ i, x i ≤ 0 then 0
    else ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ r) ^ (1 / r)

/-- Minimum characterization `M_{-∞}(x) = min_i x_i`. -/
theorem powerMean_bot {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean ⊥ hn x = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Maximum characterization `M_{+∞}(x) = max_i x_i`. -/
theorem powerMean_top {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean ⊤ hn x = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Geometric mean evaluation `M_0(x) = (∏ i, x i) ^ (1 / n)`. -/
theorem powerMean_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean 0 hn x = (∏ i : Fin n, x i) ^ (1 / (n : ℝ)) := by
  change (if (0 : ℝ) = 0 then (∏ i : Fin n, x i) ^ (1 / (n : ℝ)) else _) = _
  simp

/-- Evaluation of `powerMean (p : EReal)` for nonzero finite `p : ℝ`. -/
theorem powerMean_coe_ne_zero {p : ℝ} (hp : p ≠ 0) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean (p : EReal) hn x =
      if p < 0 ∧ ∃ i, x i ≤ 0 then 0
      else ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ p) ^ (1 / p) := by
  change (if p = 0 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Evaluation of `powerMean (p : EReal)` for strictly positive order `0 < p`. -/
theorem powerMean_coe_of_pos_order {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean (p : EReal) hn x = ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ p) ^ (1 / p) := by
  rw [powerMean_coe_ne_zero hp.ne' hn x]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hp.le)

/-- Evaluation of `powerMean (p : EReal)` for nonzero `p : ℝ` on strictly positive tuples. -/
theorem powerMean_coe_of_pos {p : ℝ} (hp : p ≠ 0) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    powerMean (p : EReal) hn x = ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ p) ^ (1 / p) := by
  rw [powerMean_coe_ne_zero hp hn x]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  rcases h with ⟨_, i, hi⟩
  exact absurd (hx i) (not_lt.mpr hi)

/-- Arithmetic mean evaluation `M_1(x) = (1 / n) * ∑ i, x i`. -/
theorem powerMean_one {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    powerMean 1 hn x = (1 / (n : ℝ)) * ∑ i : Fin n, x i := by
  change powerMean ((1 : ℝ) : EReal) hn x = _
  rw [powerMean_coe_of_pos_order zero_lt_one hn x]
  simp

/-- Harmonic mean evaluation `M_{-1}(x) = ((1 / n) * ∑ i, (x i)⁻¹)⁻¹` on positive tuples. -/
theorem powerMean_neg_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    powerMean (-1 : EReal) hn x = ((1 / (n : ℝ)) * ∑ i : Fin n, (x i)⁻¹)⁻¹ := by
  change powerMean ((-1 : ℝ) : EReal) hn x = _
  rw [powerMean_coe_of_pos (by norm_num) hn hx]
  simp [Real.rpow_neg_one]

/-- Logarithm of the geometric mean `M_0(x)` on positive tuples. -/
theorem log_powerMean_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (powerMean 0 hn x) = (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (x i) := by
  rw [powerMean_zero, Real.log_rpow (Finset.prod_pos fun i _ ↦ hx i),
    Real.log_prod fun i _ ↦ (hx i).ne']

/-- Nonnegativity of `powerMean p hn x` on nonnegative tuples. -/
theorem powerMean_nonneg (p : EReal) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ powerMean p hn x := by
  cases p with
  | bot => exact Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x fun i _ ↦ hx i
  | top => exact (hx ⟨0, hn⟩).trans (Finset.le_sup' x (Finset.mem_univ _))
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [EReal.coe_zero, powerMean_zero]
      exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hx i) _
    · rw [powerMean_coe_ne_zero hr hn x]
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) r)) _

/-- Strict positivity of `powerMean p hn x` on strictly positive tuples. -/
theorem powerMean_pos (p : EReal) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < powerMean p hn x := by
  cases p with
  | bot =>
    rw [powerMean_bot]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
    rw [hi]
    exact hx i
  | top => exact (hx ⟨0, hn⟩).trans_le (Finset.le_sup' x (Finset.mem_univ _))
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [EReal.coe_zero, powerMean_zero]
      exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hx i) _
    · rw [powerMean_coe_of_pos hr hn hx]
      exact Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn))
        (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) r)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩)) _

/-- Constant-tuple evaluation `powerMean p hn (fun _ ↦ c) = c` for `0 ≤ c`. -/
theorem powerMean_const (p : EReal) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    powerMean p hn (fun _ ↦ c) = c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  cases p with
  | bot => exact Finset.inf'_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ c
  | top => exact Finset.sup'_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ c
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [EReal.coe_zero, powerMean_zero, Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hc, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    · rw [powerMean_coe_ne_zero hr hn]
      split_ifs with h
      · exact (le_antisymm (h.2.choose_spec) hc).symm
      · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hn_pos.ne', one_mul, ← Real.rpow_mul hc, mul_one_div_cancel hr,
          Real.rpow_one]

/-- Positive homogeneity `powerMean p hn (fun i ↦ c * x i) = c * powerMean p hn x`. -/
theorem powerMean_smul (p : EReal) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    powerMean p hn (fun i ↦ c * x i) = c * powerMean p hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  cases p with
  | bot =>
    rw [powerMean_bot, powerMean_bot]
    refine le_antisymm ?_ ?_
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
      rw [hi]
      exact Finset.inf'_le (fun j ↦ c * x j) (Finset.mem_univ i)
    · exact Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ i)) hc.le
  | top =>
    rw [powerMean_top, powerMean_top]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hc.le
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
      rw [hi]
      exact Finset.le_sup' (fun j ↦ c * x j) (Finset.mem_univ i)
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [EReal.coe_zero, powerMean_zero, powerMean_zero, Finset.prod_mul_distrib,
        Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ hc.le) (Finset.prod_nonneg fun i _ ↦ hx i),
        Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    · rw [powerMean_coe_ne_zero hr hn, powerMean_coe_ne_zero hr hn]
      have hiff : (∃ i, c * x i ≤ 0) ↔ ∃ i, x i ≤ 0 :=
        ⟨fun ⟨i, hi⟩ ↦ ⟨i, nonpos_of_mul_nonpos_right hi hc⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, mul_nonpos_of_nonneg_of_nonpos hc.le hi⟩⟩
      simp only [hiff]
      split_ifs
      · rw [mul_zero]
      · simp_rw [Real.mul_rpow hc.le (hx _), ← Finset.mul_sum,
          mul_left_comm (1 / (n : ℝ)) (c ^ r)]
        rw [Real.mul_rpow (Real.rpow_nonneg hc.le r)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) r)),
          ← Real.rpow_mul hc.le, mul_one_div_cancel hr, Real.rpow_one]

private lemma powerMean_neg_eq_inv {r : ℝ} {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    powerMean ((-r : ℝ) : EReal) hn x = (powerMean (r : EReal) hn (fun i ↦ (x i)⁻¹))⁻¹ := by
  have hxinv : ∀ i, 0 < (x i)⁻¹ := fun i ↦ inv_pos.mpr (hx i)
  by_cases hr : r = 0
  · subst hr
    simp only [neg_zero, EReal.coe_zero, powerMean_zero, Finset.prod_inv_distrib,
      Real.inv_rpow (Finset.prod_pos fun i _ ↦ hx i).le, inv_inv]
  · rw [powerMean_coe_of_pos (neg_ne_zero.mpr hr) hn hx, powerMean_coe_of_pos hr hn hxinv,
      div_neg, Real.rpow_neg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le (-r)))]
    congr 1
    refine congrArg (· ^ (1 / r)) (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [Real.rpow_neg (hx i).le, Real.inv_rpow (hx i).le]

private lemma powerMean_zero_lt_coe_of_pos {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    powerMean 0 hn x < powerMean (q : EReal) hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < 1 / (n : ℝ) :=
    fun _ _ ↦ one_div_pos.mpr hn_pos
  have hw_sum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    simp [hn_pos.ne']
  have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (x i) ^ q :=
    fun i _ ↦ (Real.rpow_pos_of_pos (hx i) q).le
  have hlt : ∏ i : Fin n, ((x i) ^ q) ^ (1 / (n : ℝ)) <
      ∑ i : Fin n, (1 / (n : ℝ)) * (x i) ^ q := by
    rw [Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ _ _ hw_pos hw_sum hz_nn]
    rcases hx_ne with ⟨i, j, hij⟩
    refine ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, fun heq ↦ hij ?_⟩
    exact (Real.rpow_left_inj (hx i).le (hx j).le hq.ne').mp heq
  rw [← Finset.mul_sum] at hlt
  have hprod : ∏ i : Fin n, ((x i) ^ q) ^ (1 / (n : ℝ)) = (powerMean 0 hn x) ^ q := by
    have hl : 0 < ∏ i : Fin n, ((x i) ^ q) ^ (1 / (n : ℝ)) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hx i) q) _
    have hr : 0 < (powerMean 0 hn x) ^ q := Real.rpow_pos_of_pos (powerMean_pos 0 hn hx) q
    rw [← Real.exp_log hl, ← Real.exp_log hr]
    congr 1
    rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hx i) q) _).ne',
      Real.log_rpow (powerMean_pos 0 hn hx), log_powerMean_zero hn hx]
    simp_rw [Real.log_rpow (Real.rpow_pos_of_pos (hx _) q), Real.log_rpow (hx _)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hprod] at hlt
  rw [powerMean_coe_of_pos_order hq hn x]
  have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (powerMean_pos 0 hn hx) q).le hlt
    (one_div_pos.mpr hq)
  rwa [← Real.rpow_mul (powerMean_pos 0 hn hx).le, mul_one_div_cancel hq.ne',
    Real.rpow_one] at h1

private lemma powerMean_coe_lt_coe_of_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) {n : ℕ}
    (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    powerMean (p : EReal) hn x < powerMean (q : EReal) hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : 0 < q := hp.trans hpq
  let r : ℝ := q / p
  have hr1 : 1 < r := (one_lt_div hp).mpr hpq
  have hcvx : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ r) :=
    strictConvexOn_rpow hr1
  have hlt := hcvx.map_sum_lt (t := Finset.univ) (w := fun _ : Fin n ↦ (1 / (n : ℝ)))
    (p := fun i : Fin n ↦ (x i) ^ p) (fun _ _ ↦ one_div_pos.mpr hn_pos) (by simp [hn_pos.ne'])
    (fun i _ ↦ (Real.rpow_pos_of_pos (hx i) p).le) (by
      rcases hx_ne with ⟨i, j, hij⟩
      refine ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, fun heq ↦ hij ?_⟩
      exact (Real.rpow_left_inj (hx i).le (hx j).le hp.ne').mp heq)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hlt
  have hsum : ∑ i : Fin n, ((x i) ^ p) ^ r = ∑ i : Fin n, (x i) ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hx i).le, mul_div_cancel₀ q hp.ne']
  rw [hsum] at hlt
  rw [powerMean_coe_of_pos_order hp hn x, powerMean_coe_of_pos_order hq hn x]
  have hS : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ p :=
    mul_pos (one_div_pos.mpr hn_pos) (Finset.sum_pos
      (fun i _ ↦ Real.rpow_pos_of_pos (hx i) p) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hS r).le hlt (one_div_pos.mpr hq)
  rwa [← Real.rpow_mul hS.le, show r * (1 / q) = 1 / p by dsimp [r]; field_simp [hp.ne', hq.ne']]
    at h1

private lemma powerMean_bot_lt_coe {r : ℝ} {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    powerMean ⊥ hn x < powerMean (r : EReal) hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  have hm_pos : 0 < m := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
    rw [show m = x i from hi]
    exact hx i
  have hm_le : ∀ i, m ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
  have hex : ∃ j, m < x j := by
    rcases hx_ne with ⟨i, j, hij⟩
    by_cases hi : m = x i
    · exact ⟨j, lt_of_le_of_ne (hm_le j) (hi.symm ▸ hij)⟩
    · exact ⟨i, lt_of_le_of_ne (hm_le i) hi⟩
  obtain ⟨j₀, hj₀⟩ := hex
  rw [powerMean_bot]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [powerMean_coe_of_pos hr_neg.ne hn hx]
    have hsum_lt : ∑ i : Fin n, (x i) ^ r < ∑ _i : Fin n, m ^ r :=
      Finset.sum_lt_sum (fun i _ ↦ Real.rpow_le_rpow_of_nonpos hm_pos (hm_le i) hr_neg.le)
        ⟨j₀, Finset.mem_univ j₀, Real.rpow_lt_rpow_of_neg hm_pos hj₀ hr_neg⟩
    have havg_lt : (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ r < m ^ r := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hn_pos)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel hn_pos.ne', one_mul] at h1
      exact h1
    have hpos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ r :=
      mul_pos (one_div_pos.mpr hn_pos) (Finset.sum_pos
        (fun i _ ↦ Real.rpow_pos_of_pos (hx i) r) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    have h2 := Real.rpow_lt_rpow_of_neg hpos havg_lt (one_div_neg.mpr hr_neg)
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hr_neg.ne, Real.rpow_one] at h2
  · rw [EReal.coe_zero, powerMean_zero]
    have hprod_lt : ∏ _i : Fin n, m < ∏ i : Fin n, x i := by
      rw [← Real.log_lt_log_iff (Finset.prod_pos fun _ _ ↦ hm_pos)
        (Finset.prod_pos fun i _ ↦ hx i),
        Real.log_prod fun _ _ ↦ hm_pos.ne', Real.log_prod fun i _ ↦ (hx i).ne']
      exact Finset.sum_lt_sum (fun i _ ↦ Real.log_le_log hm_pos (hm_le i))
        ⟨j₀, Finset.mem_univ j₀, Real.log_lt_log hm_pos hj₀⟩
    rw [Finset.prod_const, Finset.card_fin] at hprod_lt
    have h2 := Real.rpow_lt_rpow (pow_pos hm_pos n).le hprod_lt (one_div_pos.mpr hn_pos)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hn_pos.ne',
      Real.rpow_one] at h2
  · rw [powerMean_coe_of_pos_order hr_pos hn x]
    have hsum_lt : ∑ _i : Fin n, m ^ r < ∑ i : Fin n, (x i) ^ r :=
      Finset.sum_lt_sum (fun i _ ↦ Real.rpow_le_rpow hm_pos.le (hm_le i) hr_pos.le)
        ⟨j₀, Finset.mem_univ j₀, Real.rpow_lt_rpow hm_pos.le hj₀ hr_pos⟩
    have havg_lt : m ^ r < (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ r := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hn_pos)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel hn_pos.ne', one_mul] at h1
      exact h1
    have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hm_pos r).le havg_lt
      (one_div_pos.mpr hr_pos)
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h2

private lemma powerMean_coe_lt_top {r : ℝ} {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    powerMean (r : EReal) hn x < powerMean ⊤ hn x := by
  have hxinv : ∀ i, 0 < (x i)⁻¹ := fun i ↦ inv_pos.mpr (hx i)
  have hxinv_ne : ∃ i j, (x i)⁻¹ ≠ (x j)⁻¹ := by
    rcases hx_ne with ⟨i, j, hij⟩
    exact ⟨i, j, fun h ↦ hij (inv_injective h)⟩
  have hlt := powerMean_bot_lt_coe (r := -r) hn hxinv hxinv_ne
  rw [powerMean_neg_eq_inv hn hxinv] at hlt
  have hinv_eq : (fun i ↦ (x i)⁻¹⁻¹) = x := funext fun i ↦ inv_inv (x i)
  rw [hinv_eq] at hlt
  have hbot_eq : powerMean ⊥ hn (fun i ↦ (x i)⁻¹) = (powerMean ⊤ hn x)⁻¹ := by
    rw [powerMean_bot, powerMean_top]
    refine le_antisymm ?_ ?_
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
      rw [hi]
      exact Finset.inf'_le (fun j ↦ (x j)⁻¹) (Finset.mem_univ i)
    · exact Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun i _ ↦
        inv_anti₀ (hx i) (Finset.le_sup' x (Finset.mem_univ i))
  rw [hbot_eq] at hlt
  exact (inv_lt_inv₀ (powerMean_pos ⊤ hn hx) (powerMean_pos _ hn hx)).mp hlt

/-- Strict monotonicity of `powerMean` in the order `p : EReal` on positive nonconstant tuples. -/
theorem powerMean_lt_of_ne {p q : EReal} (hpq : p < q) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    powerMean p hn x < powerMean q hn x := by
  have hxinv : ∀ i, 0 < (x i)⁻¹ := fun i ↦ inv_pos.mpr (hx i)
  have hxinv_ne : ∃ i j, (x i)⁻¹ ≠ (x j)⁻¹ := by
    rcases hx_ne with ⟨i, j, hij⟩
    exact ⟨i, j, fun h ↦ hij (inv_injective h)⟩
  cases p with
  | top => exact absurd hpq not_top_lt
  | bot =>
    cases q with
    | bot => exact absurd hpq (lt_irrefl _)
    | top =>
      exact (powerMean_bot_lt_coe (r := 0) hn hx hx_ne).trans
        (powerMean_coe_lt_top (r := 0) hn hx hx_ne)
    | coe b => exact powerMean_bot_lt_coe hn hx hx_ne
  | coe a =>
    cases q with
    | bot => exact absurd hpq not_lt_bot
    | top => exact powerMean_coe_lt_top hn hx hx_ne
    | coe b =>
      have hab : a < b := EReal.coe_lt_coe_iff.mp hpq
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
        · have h1 := powerMean_coe_lt_coe_of_pos (neg_pos.mpr hb_neg) (neg_lt_neg hab) hn hxinv
            hxinv_ne
          have h2 := (inv_lt_inv₀ (powerMean_pos _ hn hxinv) (powerMean_pos _ hn hxinv)).mpr h1
          have ha_eq := powerMean_neg_eq_inv (r := -a) hn hx
          have hb_eq := powerMean_neg_eq_inv (r := -b) hn hx
          rw [neg_neg] at ha_eq hb_eq
          rwa [ha_eq, hb_eq]
        · have h1 := powerMean_zero_lt_coe_of_pos (neg_pos.mpr ha_neg) hn hxinv hxinv_ne
          have h2 := (inv_lt_inv₀ (powerMean_pos _ hn hxinv) (powerMean_pos 0 hn hxinv)).mpr h1
          have ha_eq := powerMean_neg_eq_inv (r := -a) hn hx
          have h0_eq := powerMean_neg_eq_inv (r := 0) hn hx
          rw [neg_neg] at ha_eq
          rw [neg_zero, EReal.coe_zero] at h0_eq
          rwa [ha_eq, EReal.coe_zero, h0_eq]
        · have h1 := powerMean_zero_lt_coe_of_pos (neg_pos.mpr ha_neg) hn hxinv hxinv_ne
          have h2 := (inv_lt_inv₀ (powerMean_pos _ hn hxinv) (powerMean_pos 0 hn hxinv)).mpr h1
          have ha_eq := powerMean_neg_eq_inv (r := -a) hn hx
          have h0_eq := powerMean_neg_eq_inv (r := 0) hn hx
          rw [neg_neg] at ha_eq
          rw [neg_zero, EReal.coe_zero] at h0_eq
          rw [← ha_eq, ← h0_eq] at h2
          exact h2.trans (powerMean_zero_lt_coe_of_pos hb_pos hn hx hx_ne)
      · rw [EReal.coe_zero]
        exact powerMean_zero_lt_coe_of_pos hab hn hx hx_ne
      · exact powerMean_coe_lt_coe_of_pos ha_pos hab hn hx hx_ne

/-- Monotonicity of `powerMean` in the order `p : EReal` on strictly positive tuples. -/
theorem powerMean_le_powerMean {p q : EReal} (hpq : p ≤ q) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    powerMean p hn x ≤ powerMean q hn x := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · by_cases hne : ∃ i j, x i ≠ x j
    · exact (powerMean_lt_of_ne hlt hn hx hne).le
    · push Not at hne
      have hconst : x = fun _ ↦ x ⟨0, hn⟩ := funext fun i ↦ hne i ⟨0, hn⟩
      rw [hconst, powerMean_const p hn (hx ⟨0, hn⟩).le, powerMean_const q hn (hx ⟨0, hn⟩).le]

/-- Monotonicity of `powerMean` in the order `p : EReal` on nonnegative tuples. -/
theorem powerMean_le_powerMean_of_nonneg {p q : EReal} (hpq : p ≤ q) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    powerMean p hn x ≤ powerMean q hn x := by
  by_cases hpos : ∀ i, 0 < x i
  · exact powerMean_le_powerMean hpq hn hpos
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hx0 : x i₀ = 0 := le_antisymm hi₀ (hx i₀)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    cases p with
    | bot =>
      have h0 : powerMean ⊥ hn x = 0 :=
        le_antisymm ((Finset.inf'_le x (Finset.mem_univ i₀)).trans_eq hx0)
          (powerMean_nonneg ⊥ hn hx)
      rw [h0]
      exact powerMean_nonneg q hn hx
    | top =>
      rw [top_le_iff.mp hpq]
    | coe a =>
      rcases le_or_gt a 0 with ha | ha
      · have h0 : powerMean (a : EReal) hn x = 0 := by
          rcases eq_or_lt_of_le ha with rfl | ha_neg
          · rw [EReal.coe_zero, powerMean_zero, Finset.prod_eq_zero (Finset.mem_univ i₀) hx0,
              Real.zero_rpow (one_div_ne_zero hn_pos.ne')]
          · rw [powerMean_coe_ne_zero ha_neg.ne hn x]
            exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha_neg, i₀, hi₀⟩ h
        rw [h0]
        exact powerMean_nonneg q hn hx
      · cases q with
        | bot => exact absurd hpq (not_le.mpr (EReal.bot_lt_coe a))
        | top =>
          rw [powerMean_coe_of_pos_order ha hn x, powerMean_top]
          set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
          have hM : 0 ≤ M := (hx ⟨0, hn⟩).trans (Finset.le_sup' x (Finset.mem_univ _))
          have hsum : (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ a ≤ M ^ a := by
            calc (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ a
                ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, M ^ a :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                    Real.rpow_le_rpow (hx i) (Finset.le_sup' x (Finset.mem_univ i)) ha.le)
                    (by positivity)
              _ = M ^ a := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                  one_div_mul_cancel hn_pos.ne', one_mul]
          have h1 := Real.rpow_le_rpow
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) a))
            hsum (by positivity : 0 ≤ 1 / a)
          rwa [← Real.rpow_mul hM, mul_one_div_cancel ha.ne', Real.rpow_one] at h1
        | coe b =>
          have hab : a ≤ b := EReal.coe_le_coe_iff.mp hpq
          have hb : 0 < b := ha.trans_le hab
          rw [powerMean_coe_of_pos_order ha hn x, powerMean_coe_of_pos_order hb hn x]
          have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (b / a)) :=
            convexOn_rpow ((one_le_div ha).mpr hab)
          have hle := hcvx.map_sum_le (t := Finset.univ) (w := fun _ : Fin n ↦ (1 / (n : ℝ)))
            (p := fun i : Fin n ↦ (x i) ^ a) (fun _ _ ↦ by positivity) (by simp [hn_pos.ne'])
            (fun i _ ↦ Real.rpow_nonneg (hx i) a)
          simp only [smul_eq_mul, ← Finset.mul_sum] at hle
          have hsum : ∑ i : Fin n, ((x i) ^ a) ^ (b / a) = ∑ i : Fin n, (x i) ^ b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_mul (hx i), mul_div_cancel₀ b ha.ne']
          rw [hsum] at hle
          have hS : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ a :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) a)
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hS _) hle (by positivity : 0 ≤ 1 / b)
          rwa [← Real.rpow_mul hS, show (b / a) * (1 / b) = 1 / a by
            field_simp [ha.ne', hb.ne']] at h1

end Real

namespace Papers.arxiv_2405_11947

/-! ### 1. Means, strict power-mean comparison, and target ratio -/

/-- Arithmetic mean `A_n` of `x : Fin n → ℝ` (`0 < n`), defined as `Real.powerMean 1 hn x`. -/
noncomputable def arithMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Real.powerMean 1 hn x

/-- Unfolding equation for `arithMean`. -/
theorem arithMean_def {n : ℕ} (hn : 0 < n) :
    arithMean hn = Real.powerMean 1 hn := by
  ext x
  rw [arithMean]

/-- Pointwise evaluation formula for `arithMean`. -/
@[simp]
theorem arithMean_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    arithMean hn x = Real.powerMean 1 hn x := by
  rw [arithMean]

/-- Explicit sum formula `arithMean hn x = (∑ i, x i) / n`. -/
theorem arithMean_eq_sum_div {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    arithMean hn x = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [arithMean_apply, Real.powerMean_one, one_div, inv_mul_eq_div]

/-- Geometric mean `G_n` of `x : Fin n → ℝ` (`0 < n`), defined as `Real.powerMean 0 hn x`. -/
noncomputable def geomMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Real.powerMean 0 hn x

/-- Unfolding equation for `geomMean`. -/
theorem geomMean_def {n : ℕ} (hn : 0 < n) :
    geomMean hn = Real.powerMean 0 hn := by
  ext x
  rw [geomMean]

/-- Pointwise evaluation formula for `geomMean`. -/
@[simp]
theorem geomMean_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    geomMean hn x = Real.powerMean 0 hn x := by
  rw [geomMean]

/-- Explicit product formula `geomMean hn x = (∏ i, x i) ^ (1 / n)`. -/
theorem geomMean_eq_prod_rpow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    geomMean hn x = (∏ i : Fin n, x i) ^ (1 / (n : ℝ)) := by
  rw [geomMean_apply, Real.powerMean_zero]

/-- Harmonic mean `H_n` of `x : Fin n → ℝ` (`0 < n`),
defined as `Real.powerMean (-1) hn x`. -/
noncomputable def harmMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Real.powerMean (-1 : EReal) hn x

/-- Unfolding equation for `harmMean`. -/
theorem harmMean_def {n : ℕ} (hn : 0 < n) :
    harmMean hn = Real.powerMean (-1 : EReal) hn := by
  ext x
  rw [harmMean]

/-- Pointwise evaluation formula for `harmMean`. -/
@[simp]
theorem harmMean_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    harmMean hn x = Real.powerMean (-1 : EReal) hn x := by
  rw [harmMean]

/-- Explicit reciprocal formula `harmMean hn x = n / ∑ i, (x i)⁻¹` on positive inputs. -/
theorem harmMean_eq_div_sum_inv {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    harmMean hn x = (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ := by
  rw [harmMean_apply, Real.powerMean_neg_one hn hx, one_div, mul_inv_rev, inv_inv, inv_mul_eq_div]

/-- Quadratic mean `Q_n` of `x : Fin n → ℝ` (`0 < n`), defined as `Real.powerMean 2 hn x`. -/
noncomputable def quadMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Real.powerMean (2 : EReal) hn x

/-- Unfolding equation for `quadMean`. -/
theorem quadMean_def {n : ℕ} (hn : 0 < n) :
    quadMean hn = Real.powerMean (2 : EReal) hn := by
  ext x
  rw [quadMean]

/-- Pointwise evaluation formula for `quadMean`. -/
@[simp]
theorem quadMean_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    quadMean hn x = Real.powerMean (2 : EReal) hn x := by
  rw [quadMean]

/-- Explicit square-root formula `quadMean hn x = √((∑ i, x i ^ 2) / n)`. -/
theorem quadMean_eq_sqrt_sum_sq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    quadMean hn x = √((∑ i : Fin n, x i ^ 2) / (n : ℝ)) := by
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  rw [quadMean_apply, h2, Real.powerMean_coe_of_pos_order (by norm_num) hn x]
  simp only [Real.rpow_two, one_div, Real.sqrt_eq_rpow]
  congr 1
  ring

/-- Strict power-mean inequality for nonnegative nonconstant tuples when the upper order is
strictly positive: `Real.powerMean (p : EReal) hn x < Real.powerMean (q : EReal) hn x`. -/
theorem powerMean_lt_of_nonneg_of_pos_right {p q : ℝ} (hpq : p < q) (hq : 0 < q) {n : ℕ}
    (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : ∃ i j, x i ≠ x j) :
    Real.powerMean (p : EReal) hn x < Real.powerMean (q : EReal) hn x := by
  by_cases hpos : ∀ i, 0 < x i
  · exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hpq) hn hpos hx_ne
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hx_i₀ : x i₀ = 0 := le_antisymm hi₀ (hx i₀)
    have hex_pos : ∃ j₀, 0 < x j₀ := by
      rcases hx_ne with ⟨i, j, hij⟩
      by_cases hi : x i = 0
      · refine ⟨j, lt_of_le_of_ne (hx j) ?_⟩
        intro hj
        exact hij (hi.trans hj)
      · exact ⟨i, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
    obtain ⟨j₀, hj₀⟩ := hex_pos
    have hq_pos : 0 < Real.powerMean (q : EReal) hn x := by
      rw [Real.powerMean_coe_of_pos_order hq hn x]
      refine Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)) ?_) _
      exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (hx i) q)
        ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos hj₀ q⟩
    rcases le_or_gt p 0 with hp0 | hp0
    · have hp_zero : Real.powerMean (p : EReal) hn x = 0 := by
        rcases eq_or_lt_of_le hp0 with rfl | hp_neg
        · rw [EReal.coe_zero, Real.powerMean_zero,
            Finset.prod_eq_zero (Finset.mem_univ i₀) hx_i₀,
            Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
        · rw [Real.powerMean_coe_ne_zero hp_neg.ne hn x]
          split_ifs with h
          · rfl
          · exact absurd ⟨hp_neg, i₀, hi₀⟩ h
      rw [hp_zero]
      exact hq_pos
    · rw [Real.powerMean_coe_of_pos_order hp0 hn x, Real.powerMean_coe_of_pos_order hq hn x]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hscvx : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q / p)) :=
        strictConvexOn_rpow ((one_lt_div hp0).mpr hpq)
      have hne_pow : (x i₀) ^ p ≠ (x j₀) ^ p := by
        rw [hx_i₀, Real.zero_rpow hp0.ne']
        exact (Real.rpow_pos_of_pos hj₀ p).ne
      have hlt := hscvx.map_sum_lt (t := Finset.univ) (w := fun _ : Fin n ↦ (1 / (n : ℝ)))
        (p := fun i : Fin n ↦ (x i) ^ p) (fun _ _ ↦ by positivity) (by simp [hn_pos.ne'])
        (fun i _ ↦ Real.rpow_nonneg (hx i) p)
        ⟨i₀, Finset.mem_univ _, j₀, Finset.mem_univ _, hne_pow⟩
      simp only [smul_eq_mul, ← Finset.mul_sum] at hlt
      have hsum : ∑ i : Fin n, ((x i) ^ p) ^ (q / p) = ∑ i : Fin n, (x i) ^ q := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (hx i), mul_div_cancel₀ q hp0.ne']
      rw [hsum] at hlt
      have hS : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ p :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) p)
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hS _) hlt (by positivity : 0 < 1 / q)
      rwa [← Real.rpow_mul hS, show (q / p) * (1 / q) = 1 / p by
        field_simp [hp0.ne', hq.ne']] at h1

/-- The target mean-difference ratio `(A_n - G_n) / (P_α - G_n)`. -/
noncomputable def meanRatio (α : ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  (arithMean hn x - geomMean hn x) / (Real.powerMean (α : EReal) hn x - geomMean hn x)

/-- Unfolding equation for `meanRatio`. -/
theorem meanRatio_def (α : ℝ) {n : ℕ} (hn : 0 < n) :
    meanRatio α hn = fun x ↦
      (arithMean hn x - geomMean hn x) /
        (Real.powerMean (α : EReal) hn x - geomMean hn x) := by
  ext x
  rw [meanRatio]

/-- Pointwise evaluation formula for `meanRatio`. -/
@[simp]
theorem meanRatio_apply (α : ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    meanRatio α hn x =
      (arithMean hn x - geomMean hn x) / (Real.powerMean (α : EReal) hn x - geomMean hn x) := by
  rw [meanRatio]

/-- Positive homogeneity of `meanRatio` on nonnegative tuples. -/
theorem meanRatio_smul (α : ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    meanRatio α hn (fun i ↦ c * x i) = meanRatio α hn x := by
  simp only [meanRatio_apply, arithMean_apply, geomMean_apply,
    Real.powerMean_smul _ hn hc hx, ← mul_sub]
  exact mul_div_mul_left _ _ hc.ne'

/-! ### 2. Unit simplex and auxiliary ratio `qFun` -/

/-- Arithmetic mean on `Optimization.unitSimplex (Fin n)` equals `1 / n`. -/
theorem arithMean_of_mem_unitSimplex {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Optimization.unitSimplex (Fin n)) :
    arithMean hn x = (n : ℝ)⁻¹ := by
  rw [Optimization.mem_unitSimplex_iff] at hx
  rw [arithMean_eq_sum_div, hx.2, one_div]

/-- The auxiliary continuous ratio `q(x_1, ..., x_n)` on the unit simplex (`r = 1 / α`). -/
noncomputable def qFun (r : ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  if ∀ i, x i = (n : ℝ)⁻¹ then r / (r - 1)
  else (geomMean hn x - (n : ℝ)⁻¹) / (Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹)

/-- Unfolding equation for `qFun`. -/
theorem qFun_def (r : ℝ) {n : ℕ} (hn : 0 < n) :
    qFun r hn = fun x ↦
      if ∀ i, x i = (n : ℝ)⁻¹ then r / (r - 1)
      else (geomMean hn x - (n : ℝ)⁻¹) /
        (Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹) := by
  ext x
  rw [qFun]

/-- Evaluation of `qFun` at the center `(1/n, ..., 1/n)`. -/
@[simp]
theorem qFun_const_inv (r : ℝ) {n : ℕ} (hn : 0 < n) :
    qFun r hn (fun _ ↦ (n : ℝ)⁻¹) = r / (r - 1) := by
  rw [qFun_def]
  simp

/-- Evaluation of `qFun` away from `(1/n, ..., 1/n)`. -/
theorem qFun_of_ne_const_inv (r : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ¬ ∀ i, x i = (n : ℝ)⁻¹) :
    qFun r hn x =
      (geomMean hn x - (n : ℝ)⁻¹) /
        (Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹) := by
  rw [qFun_def]
  simp [hx]

/-- On `Optimization.unitSimplex (Fin n)`, if `x` is not constant and `P_{1/r}(x) ≠ G_n(x)`, then
`qFun r hn x ≠ 1` and
`meanRatio (1 / r) hn x = -(1 / ((qFun r hn x)⁻¹ - 1)) = qFun r hn x / (qFun r hn x - 1)`. -/
theorem meanRatio_eq_qFun {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n)) (hx_ne : ∃ i j, x i ≠ x j)
    (hPG : Real.powerMean ((1 / r : ℝ) : EReal) hn x ≠ geomMean hn x) :
    qFun r hn x ≠ 1 ∧
      meanRatio (1 / r) hn x = -(1 / ((qFun r hn x)⁻¹ - 1)) ∧
      meanRatio (1 / r) hn x = qFun r hn x / (qFun r hn x - 1) := by
  have hx_nonneg : ∀ i, 0 ≤ x i := (Optimization.mem_unitSimplex_iff.mp hx_mem).1
  have hx_not_const : ¬ ∀ i, x i = (n : ℝ)⁻¹ := by
    intro hconst
    rcases hx_ne with ⟨i, j, hij⟩
    exact hij ((hconst i).trans (hconst j).symm)
  have hA : arithMean hn x = (n : ℝ)⁻¹ := arithMean_of_mem_unitSimplex hn hx_mem
  have hG_lt_A : geomMean hn x < (n : ℝ)⁻¹ := by
    rw [← hA, geomMean_apply, arithMean_apply]
    exact powerMean_lt_of_nonneg_of_pos_right zero_lt_one zero_lt_one hn hx_nonneg hx_ne
  have hP_ne_A : Real.powerMean ((1 / r : ℝ) : EReal) hn x ≠ (n : ℝ)⁻¹ := by
    intro hPA
    rw [← hA, arithMean_apply] at hPA
    have hr_ne : (1 / r : ℝ) ≠ 1 := fun h ↦
      hr1 (by rw [div_eq_one_iff_eq hr0] at h; exact h.symm)
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact (powerMean_lt_of_nonneg_of_pos_right hlt zero_lt_one hn hx_nonneg hx_ne).ne hPA
    · have hpos_1r : 0 < (1 / r : ℝ) := zero_lt_one.trans hgt
      exact (powerMean_lt_of_nonneg_of_pos_right hgt hpos_1r hn hx_nonneg hx_ne).ne' hPA
  have hq_val : qFun r hn x =
      (geomMean hn x - (n : ℝ)⁻¹) /
        (Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹) :=
    qFun_of_ne_const_inv r hn hx_not_const
  have hG_sub : geomMean hn x - (n : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hG_lt_A.ne
  have hP_sub : Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr hP_ne_A
  have hq_ne0 : qFun r hn x ≠ 0 := by
    rw [hq_val]
    exact div_ne_zero hG_sub hP_sub
  have hq_sub1_eq : qFun r hn x - 1 =
      (geomMean hn x - Real.powerMean ((1 / r : ℝ) : EReal) hn x) /
        (Real.powerMean ((1 / r : ℝ) : EReal) hn x - (n : ℝ)⁻¹) := by
    rw [hq_val, div_sub_one hP_sub]
    congr 1
    ring
  have hq_ne1 : qFun r hn x ≠ 1 := by
    rw [← sub_ne_zero, hq_sub1_eq]
    exact div_ne_zero (sub_ne_zero.mpr hPG.symm) hP_sub
  have hratio : meanRatio (1 / r) hn x = qFun r hn x / (qFun r hn x - 1) := by
    rw [meanRatio_apply, hA, hq_sub1_eq, hq_val,
      div_div_div_cancel_right₀ hP_sub _ _,
      ← neg_sub (geomMean hn x) (n : ℝ)⁻¹,
      ← neg_sub (geomMean hn x) (Real.powerMean ((1 / r : ℝ) : EReal) hn x),
      neg_div_neg_eq]
  refine ⟨hq_ne1, ?_, hratio⟩
  have hq_inv : (qFun r hn x)⁻¹ - 1 = -(qFun r hn x - 1) / qFun r hn x := by
    field_simp [hq_ne0]
    ring
  rw [hratio, hq_inv, one_div_div, div_neg, neg_neg]

/-! ### 3. Two-value parametrization and 1D curves -/

/-- The two-value tuple `(x, ..., x, 1 - (n - 1) x)` on `Fin n`. -/
noncomputable def twoPointTuple (n : ℕ) (x : ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) + 1 = n then 1 - ((n : ℝ) - 1) * x else x

/-- Unfolding equation for `twoPointTuple`. -/
theorem twoPointTuple_def (n : ℕ) (x : ℝ) :
    twoPointTuple n x = fun i : Fin n ↦
      if (i : ℕ) + 1 = n then 1 - ((n : ℝ) - 1) * x else x := by
  ext i
  rw [twoPointTuple]

/-- Pointwise evaluation formula for `twoPointTuple`. -/
@[simp]
theorem twoPointTuple_apply (n : ℕ) (x : ℝ) (i : Fin n) :
    twoPointTuple n x i = if (i : ℕ) + 1 = n then 1 - ((n : ℝ) - 1) * x else x := by
  rw [twoPointTuple]

private lemma fin_add_one_eq_iff {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (i : ℕ) + 1 = n ↔ i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  constructor
  · intro h
    exact Fin.ext (by simp only; omega)
  · intro h
    subst h
    simp only
    omega

/-- Coordinate sum of `twoPointTuple n x` equals `1` when `0 < n`. -/
theorem twoPointTuple_sum_eq_one {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ i : Fin n, twoPointTuple n x i = 1 := by
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi₀ : ∀ i : Fin n, ((i : ℕ) + 1 = n ↔ i = i₀) := fin_add_one_eq_iff hn
  have hsplit : ∑ i : Fin n, twoPointTuple n x i =
      twoPointTuple n x i₀ + ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hval₀ : twoPointTuple n x i₀ = 1 - ((n : ℝ) - 1) * x := by
    rw [twoPointTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd ((hi₀ i₀).mpr rfl) h]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i = ((n : ℝ) - 1) * x := by
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i =
        ∑ _i ∈ Finset.univ.erase i₀, x := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      rw [twoPointTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd ((hi₀ i).mp h) hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
    simp
  rw [hsplit, hval₀, hrest]
  ring

/-- Nonnegativity of `twoPointTuple n x` on `[0, (n - 1)⁻¹]` when `1 < n`. -/
theorem twoPointTuple_mem_unitSimplex {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ ((n : ℝ) - 1)⁻¹) :
    twoPointTuple n x ∈ Optimization.unitSimplex (Fin n) := by
  refine Optimization.mem_unitSimplex_iff.mpr
    ⟨fun i ↦ ?_, twoPointTuple_sum_eq_one (Nat.zero_lt_of_lt hn) x⟩
  rw [twoPointTuple_apply]
  split_ifs
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
      linarith
    have hmul : ((n : ℝ) - 1) * x ≤ 1 := by
      calc ((n : ℝ) - 1) * x ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hx1 hn1.le
        _ = 1 := mul_inv_cancel₀ hn1.ne'
    linarith
  · exact hx0

/-- Strict positivity of `twoPointTuple n x` on `(0, (n - 1)⁻¹)` when `1 < n`. -/
theorem twoPointTuple_pos {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < ((n : ℝ) - 1)⁻¹) :
    ∀ i, 0 < twoPointTuple n x i := by
  intro i
  rw [twoPointTuple_apply]
  split_ifs
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
      linarith
    have hmul : ((n : ℝ) - 1) * x < 1 := by
      calc ((n : ℝ) - 1) * x < ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ :=
            mul_lt_mul_of_pos_left hx1 hn1
        _ = 1 := mul_inv_cancel₀ hn1.ne'
    linarith
  · exact hx0

/-- Constancy characterization for `twoPointTuple n x` when `1 < n`. -/
theorem twoPointTuple_eq_const_iff {n : ℕ} (hn : 1 < n) (x : ℝ) :
    (∀ i, twoPointTuple n x i = (n : ℝ)⁻¹) ↔ x = (n : ℝ)⁻¹ := by
  constructor
  · intro h
    have h0 := h ⟨0, Nat.zero_lt_of_lt hn⟩
    rw [twoPointTuple_apply] at h0
    have hne : (0 : ℕ) + 1 ≠ n := by omega
    simpa [hne] using h0
  · rintro rfl i
    rw [twoPointTuple_apply]
    split_ifs
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    · rfl

/-- The 1D geometric mean function `g(x) = (x ^ (n - 1) * (1 - (n - 1) x)) ^ (1 / n)`. -/
noncomputable def gCurve (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ (n - 1) * (1 - ((n : ℝ) - 1) * x)) ^ ((n : ℝ)⁻¹)

/-- Unfolding equation for `gCurve`. -/
theorem gCurve_def (n : ℕ) :
    gCurve n = fun x ↦ (x ^ (n - 1) * (1 - ((n : ℝ) - 1) * x)) ^ ((n : ℝ)⁻¹) := by
  ext x
  rw [gCurve]

/-- Pointwise evaluation formula for `gCurve`. -/
theorem gCurve_apply (n : ℕ) (x : ℝ) :
    gCurve n x = (x ^ (n - 1) * (1 - ((n : ℝ) - 1) * x)) ^ ((n : ℝ)⁻¹) := by
  rw [gCurve]

/-- On `twoPointTuple n x`, `geomMean` coincides with `gCurve n x`. -/
theorem geomMean_twoPointTuple_eq_gCurve {n : ℕ} (hn : 0 < n) (x : ℝ) :
    geomMean hn (twoPointTuple n x) = gCurve n x := by
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi₀ : ∀ i : Fin n, ((i : ℕ) + 1 = n ↔ i = i₀) := fin_add_one_eq_iff hn
  have hprod : ∏ i : Fin n, twoPointTuple n x i =
      x ^ (n - 1) * (1 - ((n : ℝ) - 1) * x) := by
    have hsplit : ∏ i : Fin n, twoPointTuple n x i =
        twoPointTuple n x i₀ * ∏ i ∈ Finset.univ.erase i₀, twoPointTuple n x i :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hval₀ : twoPointTuple n x i₀ = 1 - ((n : ℝ) - 1) * x := by
      rw [twoPointTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd ((hi₀ i₀).mpr rfl) h]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, twoPointTuple n x i = x ^ (n - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i₀, twoPointTuple n x i =
          ∏ _i ∈ Finset.univ.erase i₀, x := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [twoPointTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd ((hi₀ i).mp h) hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
    rw [hsplit, hval₀, hrest, mul_comm]
  rw [geomMean_eq_prod_rpow, gCurve_apply, hprod, one_div]

/-- The 1D power mean function `p(x)` of order `1 / r` along `twoPointTuple n x`. -/
noncomputable def pCurve (n : ℕ) (r x : ℝ) : ℝ :=
  if r < 0 ∧ (x ≤ 0 ∨ 1 - ((n : ℝ) - 1) * x ≤ 0) then 0
  else ((((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) / (n : ℝ)) ^ r

/-- Unfolding equation for `pCurve`. -/
theorem pCurve_def (n : ℕ) (r : ℝ) :
    pCurve n r = fun x ↦
      if r < 0 ∧ (x ≤ 0 ∨ 1 - ((n : ℝ) - 1) * x ≤ 0) then 0
      else ((((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) / (n : ℝ)) ^ r := by
  ext x
  rw [pCurve]

/-- Pointwise evaluation formula for `pCurve`. -/
theorem pCurve_apply (n : ℕ) (r x : ℝ) :
    pCurve n r x =
      if r < 0 ∧ (x ≤ 0 ∨ 1 - ((n : ℝ) - 1) * x ≤ 0) then 0
      else ((((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) / (n : ℝ)) ^ r := by
  rw [pCurve]

/-- On `(0, (n - 1)⁻¹)`, `pCurve` evaluates directly without the zero guard. -/
theorem pCurve_of_pos_coords {n : ℕ} (hn : 1 < n) (r : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < ((n : ℝ) - 1)⁻¹) :
    pCurve n r x =
      ((((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) / (n : ℝ)) ^ r := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hmul : ((n : ℝ) - 1) * x < 1 := by
    calc ((n : ℝ) - 1) * x < ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ :=
          mul_lt_mul_of_pos_left hx1 hn1
      _ = 1 := mul_inv_cancel₀ hn1.ne'
  have h_last : 0 < 1 - ((n : ℝ) - 1) * x := sub_pos.mpr hmul
  rw [pCurve_apply, ite_eq_right_iff.mpr]
  rintro ⟨_, hle | hle⟩
  · exact absurd hle hx0.not_ge
  · exact absurd hle h_last.not_ge

/-- On `twoPointTuple n x`, `Real.powerMean ((1 / r : ℝ) : EReal) hn` coincides with
`pCurve n r x`. -/
theorem powerMean_twoPointTuple_eq_pCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) (twoPointTuple n x) =
      pCurve n r x := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  have hi₀ : ∀ i : Fin n, ((i : ℕ) + 1 = n ↔ i = i₀) := fin_add_one_eq_iff hn_pos
  have h1r_ne : (1 / r : ℝ) ≠ 0 := one_div_ne_zero hr
  have h1r_neg : (1 / r : ℝ) < 0 ↔ r < 0 := by
    rw [one_div, inv_lt_zero]
  have hcond : ((1 / r : ℝ) < 0 ∧ ∃ i, twoPointTuple n x i ≤ 0) ↔
      (r < 0 ∧ (x ≤ 0 ∨ 1 - ((n : ℝ) - 1) * x ≤ 0)) := by
    rw [h1r_neg]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨i, hi⟩
      rw [twoPointTuple_apply] at hi
      split_ifs at hi
      · exact Or.inr hi
      · exact Or.inl hi
    · rintro (hx | hlast)
      · refine ⟨⟨0, hn_pos⟩, ?_⟩
        rw [twoPointTuple_apply]
        have hne : (0 : ℕ) + 1 ≠ n := by omega
        simpa [hne] using hx
      · refine ⟨i₀, ?_⟩
        rw [twoPointTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd ((hi₀ i₀).mpr rfl) h]
        exact hlast
  rw [Real.powerMean_coe_ne_zero h1r_ne hn_pos, pCurve_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · have hsum : ∑ i : Fin n, twoPointTuple n x i ^ (1 / r) =
        ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) := by
      have hsplit : ∑ i : Fin n, twoPointTuple n x i ^ (1 / r) =
          twoPointTuple n x i₀ ^ (1 / r) +
            ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i ^ (1 / r) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have hval₀ : twoPointTuple n x i₀ ^ (1 / r) = (1 - ((n : ℝ) - 1) * x) ^ (1 / r) := by
        rw [twoPointTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd ((hi₀ i₀).mpr rfl) h]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i ^ (1 / r) =
          ((n : ℝ) - 1) * x ^ (1 / r) := by
        have hcongr : ∑ i ∈ Finset.univ.erase i₀, twoPointTuple n x i ^ (1 / r) =
            ∑ _i ∈ Finset.univ.erase i₀, x ^ (1 / r) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          rw [twoPointTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd ((hi₀ i).mp h) hne]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn_pos]
        simp
      rw [hsplit, hval₀, hrest, add_comm]
    rw [hsum, one_div_one_div, one_div, inv_mul_eq_div]

/-- The 1D reduced ratio `f(x) = (g(x) - 1/n) / (p(x) - 1/n)` on `[0, (n - 1)⁻¹]`, extended
continuously at `x = 1/n` by `r / (r - 1)`. -/
noncomputable def fCurve (n : ℕ) (r x : ℝ) : ℝ :=
  if x = (n : ℝ)⁻¹ then r / (r - 1)
  else (gCurve n x - (n : ℝ)⁻¹) / (pCurve n r x - (n : ℝ)⁻¹)

/-- Unfolding equation for `fCurve`. -/
theorem fCurve_def (n : ℕ) (r : ℝ) :
    fCurve n r = fun x ↦
      if x = (n : ℝ)⁻¹ then r / (r - 1)
      else (gCurve n x - (n : ℝ)⁻¹) / (pCurve n r x - (n : ℝ)⁻¹) := by
  ext x
  rw [fCurve]

/-- Evaluation of `fCurve` at `x = (n : ℝ)⁻¹`. -/
@[simp]
theorem fCurve_inv (n : ℕ) (r : ℝ) :
    fCurve n r (n : ℝ)⁻¹ = r / (r - 1) := by
  rw [fCurve_def]
  simp

/-- Evaluation of `fCurve` away from `x = (n : ℝ)⁻¹`. -/
theorem fCurve_of_ne_inv {n : ℕ} (r : ℝ) {x : ℝ} (hx : x ≠ (n : ℝ)⁻¹) :
    fCurve n r x = (gCurve n x - (n : ℝ)⁻¹) / (pCurve n r x - (n : ℝ)⁻¹) := by
  rw [fCurve_def]
  simp [hx]

/-- On `twoPointTuple n x`, `qFun r hn` coincides with `fCurve n r x`. -/
theorem qFun_twoPointTuple_eq_fCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    qFun r (Nat.zero_lt_of_lt hn) (twoPointTuple n x) = fCurve n r x := by
  rw [qFun_def, fCurve_def]
  simp only [twoPointTuple_eq_const_iff hn x]
  split_ifs with h
  · rfl
  · rw [geomMean_twoPointTuple_eq_gCurve (Nat.zero_lt_of_lt hn) x,
      powerMean_twoPointTuple_eq_pCurve hn hr x]

/-- Endpoint value of `gCurve` at `0`. -/
@[simp]
theorem gCurve_zero {n : ℕ} (hn : 1 < n) : gCurve n 0 = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : n - 1 ≠ 0 := by omega
  rw [gCurve_apply, zero_pow hsub, zero_mul, Real.zero_rpow (inv_ne_zero hn_pos.ne')]

/-- Endpoint value of `gCurve` at `(n - 1)⁻¹`. -/
@[simp]
theorem gCurve_inv_sub_one {n : ℕ} (hn : 1 < n) :
    gCurve n ((n : ℝ) - 1)⁻¹ = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [gCurve_apply, mul_inv_cancel₀ hn1, sub_self, mul_zero,
    Real.zero_rpow (inv_ne_zero hn_pos.ne')]

/-- Center value of `gCurve` at `n⁻¹`. -/
@[simp]
theorem gCurve_inv {n : ℕ} (hn : 0 < n) : gCurve n (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_eq : 1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    field_simp [hn_pos.ne']
    ring
  rw [gCurve_apply, h_eq, ← pow_succ, Nat.sub_add_cancel hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hn_pos.le), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- Endpoint value of `pCurve` at `0` for `r > 0` and `r < 0`. -/
theorem pCurve_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) :
    pCurve n r 0 = if 0 < r then (n : ℝ) ^ (-r) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [pCurve_apply]
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · simp [hr_neg, hr_neg.not_gt]
  · simp only [hr_pos.not_gt, false_and, ↓reduceIte, hr_pos]
    have h1r : (0 : ℝ) < 1 / r := one_div_pos.mpr hr_pos
    rw [Real.zero_rpow h1r.ne', mul_zero, zero_add, sub_zero, Real.one_rpow,
      one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]

/-- Endpoint value of `pCurve` at `(n - 1)⁻¹` for `r > 0` and `r < 0`. -/
theorem pCurve_inv_sub_one {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) :
    pCurve n r ((n : ℝ) - 1)⁻¹ =
      if 0 < r then ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [pCurve_apply, mul_inv_cancel₀ hn1.ne', sub_self]
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · simp [hr_neg, hr_neg.not_gt]
  · simp only [hr_pos.not_gt, false_and, ↓reduceIte, hr_pos]
    have h1r : (0 : ℝ) < 1 / r := one_div_pos.mpr hr_pos
    rw [Real.zero_rpow h1r.ne', add_zero]
    have hnum : ((n : ℝ) - 1) * (((n : ℝ) - 1)⁻¹) ^ (1 / r) = ((n : ℝ) - 1) ^ (1 - 1 / r) := by
      rw [Real.inv_rpow hn1.le, ← Real.rpow_neg hn1.le]
      nth_rw 1 [← Real.rpow_one ((n : ℝ) - 1)]
      rw [← Real.rpow_add hn1]
      congr 1
    rw [hnum, Real.div_rpow (Real.rpow_nonneg hn1.le _) hn_pos.le, ← Real.rpow_mul hn1.le]
    congr 2
    field_simp [hr_pos.ne']

/-- Center value of `pCurve` at `n⁻¹`. -/
@[simp]
theorem pCurve_inv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) :
    pCurve n r (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
  rw [← powerMean_twoPointTuple_eq_pCurve hn hr (n : ℝ)⁻¹]
  have hconst : twoPointTuple n (n : ℝ)⁻¹ = fun _ ↦ (n : ℝ)⁻¹ :=
    funext ((twoPointTuple_eq_const_iff hn (n : ℝ)⁻¹).mpr rfl)
  rw [hconst, Real.powerMean_const _ (Nat.zero_lt_of_lt hn) (by positivity)]

/-- Endpoint value of `fCurve` at `0`. -/
theorem fCurve_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) :
    fCurve n r 0 = if 0 < r then (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) - 1) else 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0_ne : (0 : ℝ) ≠ (n : ℝ)⁻¹ := (inv_pos.mpr hn_pos).ne
  rw [fCurve_of_ne_inv r h0_ne, gCurve_zero hn, pCurve_zero hn hr, zero_sub]
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · simp [hr_neg.not_gt, neg_ne_zero.mpr (inv_pos.mpr hn_pos).ne']
  · simp only [hr_pos, ↓reduceIte]
    have hnr : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      calc (n : ℝ) ^ r = (n : ℝ) ^ (1 + (r - 1)) := by congr 1; ring
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (r - 1) := Real.rpow_add hn_pos 1 (r - 1)
        _ = (n : ℝ) * (n : ℝ) ^ (r - 1) := by rw [Real.rpow_one]
    have hc_ne : -(n : ℝ) ^ r ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
    have hmul_num : -(n : ℝ) ^ r * (-(n : ℝ)⁻¹) = (n : ℝ) ^ (r - 1) := by
      rw [hnr]
      field_simp [hn_pos.ne']
    have hmul_den : -(n : ℝ) ^ r * ((n : ℝ) ^ (-r) - (n : ℝ)⁻¹) = (n : ℝ) ^ (r - 1) - 1 := by
      rw [Real.rpow_neg hn_pos.le, mul_sub, neg_mul, neg_mul,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', hnr]
      have hinv : (n : ℝ) * (n : ℝ) ^ (r - 1) * (n : ℝ)⁻¹ = (n : ℝ) ^ (r - 1) := by
        field_simp [hn_pos.ne']
      rw [hinv]
      ring
    calc (-(n : ℝ)⁻¹) / ((n : ℝ) ^ (-r) - (n : ℝ)⁻¹)
        = (-(n : ℝ) ^ r * (-(n : ℝ)⁻¹)) / (-(n : ℝ) ^ r * ((n : ℝ) ^ (-r) - (n : ℝ)⁻¹)) :=
          (mul_div_mul_left _ _ hc_ne).symm
      _ = (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) - 1) := by rw [hmul_num, hmul_den]

/-- Endpoint value of `fCurve` at `(n - 1)⁻¹`. -/
theorem fCurve_inv_sub_one {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r ≠ 0) :
    fCurve n r ((n : ℝ) - 1)⁻¹ =
      if 0 < r then (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) - ((n : ℝ) - 1) ^ (r - 1)) else 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_ne : ((n : ℝ) - 1)⁻¹ ≠ (n : ℝ)⁻¹ := by
    intro h
    have := congrArg Inv.inv h
    rw [inv_inv, inv_inv] at this
    linarith
  rw [fCurve_of_ne_inv r h_ne, gCurve_inv_sub_one hn, pCurve_inv_sub_one hn hr, zero_sub]
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · simp [hr_neg.not_gt, neg_ne_zero.mpr (inv_pos.mpr hn_pos).ne']
  · simp only [hr_pos, ↓reduceIte]
    have hnr : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      calc (n : ℝ) ^ r = (n : ℝ) ^ (1 + (r - 1)) := by congr 1; ring
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (r - 1) := Real.rpow_add hn_pos 1 (r - 1)
        _ = (n : ℝ) * (n : ℝ) ^ (r - 1) := by rw [Real.rpow_one]
    have hnr_pos : (n : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hc_ne : -(n : ℝ) ^ r ≠ 0 := neg_ne_zero.mpr hnr_pos
    have hmul_num : -(n : ℝ) ^ r * (-(n : ℝ)⁻¹) = (n : ℝ) ^ (r - 1) := by
      rw [hnr]
      field_simp [hn_pos.ne']
    have hmul_den : -(n : ℝ) ^ r * (((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r - (n : ℝ)⁻¹) =
        (n : ℝ) ^ (r - 1) - ((n : ℝ) - 1) ^ (r - 1) := by
      rw [mul_sub, neg_mul, neg_mul, mul_div_cancel₀ _ hnr_pos, hnr]
      have hinv : (n : ℝ) * (n : ℝ) ^ (r - 1) * (n : ℝ)⁻¹ = (n : ℝ) ^ (r - 1) := by
        field_simp [hn_pos.ne']
      rw [hinv]
      ring
    calc (-(n : ℝ)⁻¹) / (((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r - (n : ℝ)⁻¹)
        = (-(n : ℝ) ^ r * (-(n : ℝ)⁻¹)) /
            (-(n : ℝ) ^ r * (((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r - (n : ℝ)⁻¹)) :=
          (mul_div_mul_left _ _ hc_ne).symm
      _ = (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) - ((n : ℝ) - 1) ^ (r - 1)) := by
          rw [hmul_num, hmul_den]

/-- Coordinate change `s(x) = x / (1 - (n - 1) x)`. -/
noncomputable def sMap (n : ℕ) (x : ℝ) : ℝ :=
  x / (1 - ((n : ℝ) - 1) * x)

/-- Unfolding equation for `sMap`. -/
theorem sMap_def (n : ℕ) :
    sMap n = fun x ↦ x / (1 - ((n : ℝ) - 1) * x) := by
  ext x
  rw [sMap]

/-- Pointwise evaluation formula for `sMap`. -/
theorem sMap_apply (n : ℕ) (x : ℝ) :
    sMap n x = x / (1 - ((n : ℝ) - 1) * x) := by
  rw [sMap]

/-- Value of `sMap` at `0`. -/
@[simp]
theorem sMap_zero (n : ℕ) : sMap n 0 = 0 := by
  rw [sMap_apply, zero_div]

/-- Value of `sMap` at `n⁻¹`. -/
@[simp]
theorem sMap_inv {n : ℕ} (hn : 0 < n) : sMap n (n : ℝ)⁻¹ = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sMap_apply]
  field_simp [hn0]
  ring

/-- Auxiliary factor `U(s) = (s ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (s - 1))` (with `U(1) = 1`). -/
noncomputable def uFun (r s : ℝ) : ℝ :=
  if s = 1 then 1 else (s ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (s - 1))

/-- Unfolding equation for `uFun`. -/
theorem uFun_def (r : ℝ) :
    uFun r = fun s ↦ if s = 1 then 1 else (s ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (s - 1)) := by
  ext s
  rw [uFun]

/-- Value of `uFun` at `s = 1`. -/
@[simp]
theorem uFun_one (r : ℝ) : uFun r 1 = 1 := by
  rw [uFun_def]
  simp

/-- Evaluation of `uFun` away from `s = 1`. -/
theorem uFun_of_ne_one (r : ℝ) {s : ℝ} (hs : s ≠ 1) :
    uFun r s = (s ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (s - 1)) := by
  rw [uFun_def]
  simp [hs]

/-- Auxiliary factor `V(s) = ((n - 1) * s ^ (1 / r) + 1) / n`. -/
noncomputable def vFun (n : ℕ) (r s : ℝ) : ℝ :=
  (((n : ℝ) - 1) * s ^ (1 / r) + 1) / (n : ℝ)

/-- Unfolding equation for `vFun`. -/
theorem vFun_def (n : ℕ) (r : ℝ) :
    vFun n r = fun s ↦ (((n : ℝ) - 1) * s ^ (1 / r) + 1) / (n : ℝ) := by
  ext s
  rw [vFun]

/-- Pointwise evaluation formula for `vFun`. -/
theorem vFun_apply (n : ℕ) (r s : ℝ) :
    vFun n r s = (((n : ℝ) - 1) * s ^ (1 / r) + 1) / (n : ℝ) := by
  rw [vFun]

/-- Value of `vFun` at `s = 1`. -/
@[simp]
theorem vFun_one {n : ℕ} (hn : 0 < n) (r : ℝ) : vFun n r 1 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [vFun_apply, Real.one_rpow, mul_one, sub_add_cancel, div_self hn0]

/-- Auxiliary product `W(x) = U(s(x)) * V(s(x))`. -/
noncomputable def wFun (n : ℕ) (r x : ℝ) : ℝ :=
  uFun r (sMap n x) * vFun n r (sMap n x)

/-- Unfolding equation for `wFun`. -/
theorem wFun_def (n : ℕ) (r : ℝ) :
    wFun n r = fun x ↦ uFun r (sMap n x) * vFun n r (sMap n x) := by
  ext x
  rw [wFun]

/-- Pointwise evaluation formula for `wFun`. -/
theorem wFun_apply (n : ℕ) (r x : ℝ) :
    wFun n r x = uFun r (sMap n x) * vFun n r (sMap n x) := by
  rw [wFun]

/-- Value of `wFun` at `x = n⁻¹`. -/
@[simp]
theorem wFun_inv {n : ℕ} (hn : 0 < n) (r : ℝ) : wFun n r (n : ℝ)⁻¹ = 1 := by
  rw [wFun_apply, sMap_inv hn, uFun_one, vFun_one hn, mul_one]

/-! ### 4. Extremal constants `ν_1..ν_4` and `ω_1..ω_4` -/

/-- `ν_1(n, α)`: infimum/minimum of `f` on `(1 / n, 1 / (n - 1))` (used for `α < 0`). -/
noncomputable def nu1 (n : ℕ) (α : ℝ) : ℝ :=
  sInf (fCurve n (1 / α) '' Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹)

/-- Unfolding equation for `nu1`. -/
theorem nu1_def (n : ℕ) (α : ℝ) :
    nu1 n α = sInf (fCurve n (1 / α) '' Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) := by
  rw [nu1]

/-- `ν_2(n, α)`: supremum/maximum of `f` on `(0, 1 / n)` (used for `α > 1`). -/
noncomputable def nu2 (n : ℕ) (α : ℝ) : ℝ :=
  sSup (fCurve n (1 / α) '' Set.Ioo 0 (n : ℝ)⁻¹)

/-- Unfolding equation for `nu2`. -/
theorem nu2_def (n : ℕ) (α : ℝ) :
    nu2 n α = sSup (fCurve n (1 / α) '' Set.Ioo 0 (n : ℝ)⁻¹) := by
  rw [nu2]

/-- `ν_3(n, α)`: infimum/minimum of `f` on `(0, 1 / n)` (used for `1/2 < α < 1`,
`n < 1/(1-α)`). -/
noncomputable def nu3 (n : ℕ) (α : ℝ) : ℝ :=
  sInf (fCurve n (1 / α) '' Set.Ioo 0 (n : ℝ)⁻¹)

/-- Unfolding equation for `nu3`. -/
theorem nu3_def (n : ℕ) (α : ℝ) :
    nu3 n α = sInf (fCurve n (1 / α) '' Set.Ioo 0 (n : ℝ)⁻¹) := by
  rw [nu3]

/-- `ν_4(n, α)`: supremum/maximum of `f` on `(1/n, 1/(n-1))` (used for `0 < α < 1/2`,
`n < 1/α`). -/
noncomputable def nu4 (n : ℕ) (α : ℝ) : ℝ :=
  sSup (fCurve n (1 / α) '' Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹)

/-- Unfolding equation for `nu4`. -/
theorem nu4_def (n : ℕ) (α : ℝ) :
    nu4 n α = sSup (fCurve n (1 / α) '' Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) := by
  rw [nu4]

/-- Best upper bound `ω_1(n, α) = ν_1 / (ν_1 - 1)` for `α < 0`. -/
noncomputable def omega1 (n : ℕ) (α : ℝ) : ℝ :=
  nu1 n α / (nu1 n α - 1)

/-- Unfolding equation for `omega1`. -/
theorem omega1_def (n : ℕ) (α : ℝ) :
    omega1 n α = nu1 n α / (nu1 n α - 1) := by
  rw [omega1]

/-- Best lower bound `ω_2(n, α) = ν_2 / (ν_2 - 1)` for `α > 1`. -/
noncomputable def omega2 (n : ℕ) (α : ℝ) : ℝ :=
  nu2 n α / (nu2 n α - 1)

/-- Unfolding equation for `omega2`. -/
theorem omega2_def (n : ℕ) (α : ℝ) :
    omega2 n α = nu2 n α / (nu2 n α - 1) := by
  rw [omega2]

/-- Best upper bound `ω_3(n, α) = ν_3 / (ν_3 - 1)` for `1/2 < α < 1`, `n < 1/(1 - α)`. -/
noncomputable def omega3 (n : ℕ) (α : ℝ) : ℝ :=
  nu3 n α / (nu3 n α - 1)

/-- Unfolding equation for `omega3`. -/
theorem omega3_def (n : ℕ) (α : ℝ) :
    omega3 n α = nu3 n α / (nu3 n α - 1) := by
  rw [omega3]

/-- Best lower bound `ω_4(n, α) = ν_4 / (ν_4 - 1)` for `0 < α < 1/2`, `n < 1 / α`. -/
noncomputable def omega4 (n : ℕ) (α : ℝ) : ℝ :=
  nu4 n α / (nu4 n α - 1)

/-- Unfolding equation for `omega4`. -/
theorem omega4_def (n : ℕ) (α : ℝ) :
    omega4 n α = nu4 n α / (nu4 n α - 1) := by
  rw [omega4]

end Papers.arxiv_2405_11947
