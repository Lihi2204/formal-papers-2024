module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_16968.HorizontalDiff

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-$w$ Horizontal Deviation Asymptotics ($w \le k$)

Formalizes the $X + Y + Z$ decomposition and two-sided asymptotic bounds for $\Delta_\sigma(w)$
($11 \le w \le k - 1$) and the horizontal behavior of the expected density factor
$\mathcal{DFR}_\sigma(k, w) = (w + 1)\,\mathcal{DR}_\sigma(k, w)$ across small and large windows
$w \le k$, from Section 3.3 (second part) of Shay Golan and Arseny M. Shur, *Expected Density of
Random Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`), under standard Lean axioms. (Sharp
thresholds for $\sigma = 2$ and $\sigma = 10$ appear in
`Papers.arxiv_2410_16968.HorizontalThresholds`.)

## Main declarations

- **Asymptotic decomposition and bounds on $\Delta_\sigma(w)$**:
  `tildeDeltaX`, `tildeDeltaY`, `tildeDeltaZ`, `tildeDelta_eq_X_add_Y_add_Z`, `deltaY1`, `deltaY2`,
  `deltaZConst`, `deltaConstPrime`, `deltaConstUpper`, `deltaConstPrime_pos`,
  `deltaConstUpper_pos`, `deltaDev_bigw_bounds`, `exists_consts_deltaDev_bigw`,
  `exists_consts_deviation_sub_bigw`.
- **Horizontal behavior of $\mathcal{DFR}_\sigma(k, w)$**:
  `densityFactor_eq_two_add`, `densityFactor_gt_two_of_le_eleven`, `horizUpperThreshold`,
  `horizDevLowerConst`, `horizDevUpperConst`, `neg_devFormula_bounds`, `neg_deltaDev_isTheta`,
  `neg_devFormula_isTheta`, `densityFactor_lt_two_of_ge_threshold`,
  `randDensity_baseline_gap_bounds`, `densityFactor_gap_bounds`,
  `horizontal_densityFactor_behavior`, `not_densityFactor_gap_le_div_w_pow`,
  `not_densityFactor_diag_isBigO_div_w_pow`.

## Source correspondence

Corresponds to `arxiv.tex` (Section 3.3, lines 537–597,
`arXiv:2410.16968v2`): `\label{l:delta_bigw}` and `\label{t:horiz}`.

## Formalization Notes

In part (ii) of `\label{t:horiz}` (`arxiv.tex`, line 587, `arXiv:2410.16968v2`), the text states
$2 - \mathcal{DFR}_\sigma(k, w) = \Theta\!\left(\frac{1}{w\sigma^k}\right)$ for
$w_\sigma' \le w \le k$. Because $\mathrm{dev}_\sigma(w) = -\Theta(\sigma^w / w)$
(`neg_devFormula_bounds`), the unscaled density gap satisfies
$\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w) = -\frac{\mathrm{dev}_\sigma(w)}{\sigma^{w+k}} =
\Theta\!\left(\frac{1}{w\sigma^k}\right)$ (`randDensity_baseline_gap_bounds`), whereas multiplying
by $w + 1$ in $\mathcal{DFR}_\sigma(k, w) = (w + 1)\,\mathcal{DR}_\sigma(k, w)$ cancels the $1/w$
factor and yields $2 - \mathcal{DFR}_\sigma(k, w) = \Theta\!\left(\frac{1}{\sigma^k}\right)$
(`densityFactor_gap_bounds`, `horizontal_densityFactor_behavior`). Indeed, no constant $C > 0$ and
threshold $w' \ge 11$ can satisfy $2 - \mathcal{DFR}_\sigma(k, w) \le \frac{C}{w\sigma^k}$ for all
$w' \le w \le k$ (`not_densityFactor_gap_le_div_w_pow`, `not_densityFactor_diag_isBigO_div_w_pow`).
-/

public section

namespace Papers.arxiv_2410_16968

open scoped ArithmeticFunction.Moebius

section BigWindowDeltaBounds

private def pairContrib (σ w p d : ℕ) : ℚ :=
  (μ d : ℚ) * (σ : ℚ) ^ (p / d) *
    if p ≤ w then
      (σ : ℚ) ^ (w - p) * (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ))
    else -(w : ℚ)

private def sPairs (w : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (w + 1)) ×ˢ (Finset.Icc 1 (w + 1))).filter
    fun pd ↦ pd.2 ∈ pd.1.divisors ∧ μ pd.2 ≠ 0

private lemma mul_pred_eq_sub {p d : ℕ} (hdvd : d ∣ p) : (p / d) * (d - 1) = p - p / d := by
  rcases d with _ | d
  · rcases zero_dvd_iff.mp hdvd with rfl; rfl
  · exact Nat.eq_sub_of_add_eq ((Nat.mul_succ _ _).symm.trans (Nat.div_mul_cancel hdvd))

private lemma tildeDelta_eq_sum_sPairs (σ w : ℕ) :
    tildeDelta σ w = ∑ pd ∈ sPairs w, pairContrib σ w pd.1 pd.2 := by
  have hrow : ∀ p ∈ Finset.Icc 1 (w + 1),
      ∑ d ∈ (Finset.Icc 1 (w + 1)).filter (fun d ↦ d ∈ p.divisors ∧ μ d ≠ 0),
        pairContrib σ w p d =
      (List.primCount σ p : ℚ) *
        if p ≤ w then
          (σ : ℚ) ^ (w - p) * (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ))
        else -(w : ℚ) := fun p hp ↦ by
    rcases Finset.mem_Icc.mp hp with ⟨hp1, hpw1⟩
    have hsub : (Finset.Icc 1 (w + 1)).filter (fun d ↦ d ∈ p.divisors ∧ μ d ≠ 0) =
        p.divisors.filter (fun d ↦ μ d ≠ 0) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hd, hμ⟩ ↦ ⟨⟨Nat.pos_of_mem_divisors hd,
        le_trans (Nat.le_of_dvd hp1 (Nat.dvd_of_mem_divisors hd)) hpw1⟩, hd, hμ⟩⟩
    have hsum_eq : ∑ d ∈ p.divisors.filter (fun d ↦ μ d ≠ 0), pairContrib σ w p d =
        ∑ d ∈ p.divisors, pairContrib σ w p d :=
      Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ by
        have hμ0 : μ d = 0 := by simpa [hd] using hnot
        simp [pairContrib, hμ0]
    rw [hsub, hsum_eq]
    simp only [pairContrib, ← Finset.sum_mul, List.primCount_def, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast]
  rw [sPairs, Finset.sum_filter, Finset.sum_product]
  have hprod : ∀ p ∈ Finset.Icc 1 (w + 1),
      (∑ d ∈ Finset.Icc 1 (w + 1),
        if d ∈ p.divisors ∧ μ d ≠ 0 then pairContrib σ w p d else 0) =
      ∑ d ∈ (Finset.Icc 1 (w + 1)).filter (fun d ↦ d ∈ p.divisors ∧ μ d ≠ 0),
        pairContrib σ w p d := fun p _ ↦ (Finset.sum_filter _ _).symm
  rw [Finset.sum_congr rfl hprod, Finset.sum_congr rfl hrow,
    show Finset.Icc 1 (w + 1) = insert (w + 1) (Finset.Icc 1 w) by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), tildeDelta_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hp).2 h]; ring

/-- Leading three-coefficient part $X = (2\sigma + 6 - w)\sigma^{w-1}$ of $\tilde{\Delta}_\sigma(w)$
for $w \ge 11$. -/
def tildeDeltaX (σ w : ℕ) : ℚ := (2 * (σ : ℚ) + 6 - (w : ℚ)) * (σ : ℚ) ^ (w - 1)

/-- Definitional unfolding of `tildeDeltaX`. -/
theorem tildeDeltaX_def (σ w : ℕ) :
    tildeDeltaX σ w = (2 * (σ : ℚ) + 6 - (w : ℚ)) * (σ : ℚ) ^ (w - 1) := by rfl

/-- Intermediate part $Y = (w - 4)\sigma^{w-2} + (20 - 2w)\sigma^{w-3} + (3w - 30)\sigma^{w-4} -
8\sigma^{w-5}$ of $\tilde{\Delta}_\sigma(w)$ arising from $2 \le m \le 5$. -/
def tildeDeltaY (σ w : ℕ) : ℚ :=
  ((w : ℚ) - 4) * (σ : ℚ) ^ (w - 2) + (20 - 2 * (w : ℚ)) * (σ : ℚ) ^ (w - 3) +
    (3 * (w : ℚ) - 30) * (σ : ℚ) ^ (w - 4) - 8 * (σ : ℚ) ^ (w - 5)

/-- Definitional unfolding of `tildeDeltaY`. -/
theorem tildeDeltaY_def (σ w : ℕ) :
    tildeDeltaY σ w = ((w : ℚ) - 4) * (σ : ℚ) ^ (w - 2) +
      (20 - 2 * (w : ℚ)) * (σ : ℚ) ^ (w - 3) +
      (3 * (w : ℚ) - 30) * (σ : ℚ) ^ (w - 4) - 8 * (σ : ℚ) ^ (w - 5) := by rfl

/-- Remainder sum $Z$ of $\tilde{\Delta}_\sigma(w)$ over squarefree divisor pairs with
$m = p - p / d \ge 6$. -/
def tildeDeltaZ (σ w : ℕ) : ℚ :=
  ∑ pd ∈ (sPairs w).filter (fun pd ↦ 6 ≤ pd.1 - pd.1 / pd.2), pairContrib σ w pd.1 pd.2

private lemma tildeDeltaZ_eq (σ w : ℕ) :
    tildeDeltaZ σ w =
      ∑ pd ∈ (sPairs w).filter (fun pd ↦ 6 ≤ pd.1 - pd.1 / pd.2), pairContrib σ w pd.1 pd.2 := rfl

private lemma sum_Icc_two_mul (w : ℕ) :
    ∑ p ∈ Finset.Icc 1 w, (2 * (p : ℚ)) = (w : ℚ) * ((w : ℚ) + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 w), ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_sPairs_zero (σ w : ℕ) :
    ∑ pd ∈ (sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = 0), pairContrib σ w pd.1 pd.2 =
      (w : ℚ) * (σ : ℚ) ^ w := by
  have hset : (sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = 0) =
      (Finset.Icc 1 (w + 1)).image (fun p ↦ (p, 1)) := by
    ext ⟨p, d⟩
    rw [Finset.mem_filter, sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨⟨hp1, hpw1⟩, ⟨hd1, _⟩⟩, ⟨hdvd, _⟩, _⟩, hm0⟩
      dsimp only at hdvd hm0
      have hmul := (mul_pred_eq_sub hdvd).trans hm0
      have hq1 : 1 ≤ p / d := Nat.div_pos (Nat.le_of_dvd hp1 hdvd) hd1
      have hd1_eq : d = 1 := by
        by_contra hne
        have : 1 * 1 ≤ (p / d) * (d - 1) := Nat.mul_le_mul hq1 (by omega)
        omega
      exact ⟨p, Finset.mem_Icc.mpr ⟨hp1, hpw1⟩, Prod.ext rfl hd1_eq.symm⟩
    · rintro ⟨p', hp', hpd⟩
      rcases Prod.mk.inj hpd with ⟨rfl, rfl⟩
      rcases Finset.mem_Icc.mp hp' with ⟨hp1, hpw1⟩
      refine ⟨⟨⟨⟨hp1, hpw1⟩, ⟨le_rfl, by omega⟩⟩, ⟨one_dvd _, by omega⟩, ?_⟩, by simp⟩
      rw [ArithmeticFunction.moebius_apply_one]; decide
  rw [hset, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
  simp only [pairContrib, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one]
  rw [show Finset.Icc 1 (w + 1) = insert (w + 1) (Finset.Icc 1 w) by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hterm : ∀ p ∈ Finset.Icc 1 w,
      (σ : ℚ) ^ p * (if p ≤ w then (σ : ℚ) ^ (w - p) *
        (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)) else -(w : ℚ)) =
      (σ : ℚ) ^ w * (((w : ℚ) + 2) * (σ : ℚ) - (w : ℚ)) +
        (σ : ℚ) ^ w * (1 - (σ : ℚ)) * (2 * (p : ℚ)) := fun p hp ↦ by
    have hpw : p ≤ w := (Finset.mem_Icc.mp hp).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpw h]
    have hpow : (σ : ℚ) ^ p * (σ : ℚ) ^ (w - p) = (σ : ℚ) ^ w := by
      rw [← pow_add]; congr 1; omega
    calc (σ : ℚ) ^ p * ((σ : ℚ) ^ (w - p) *
          (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)))
        = ((σ : ℚ) ^ p * (σ : ℚ) ^ (w - p)) *
            (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show w + 1 - 1 = w by omega, nsmul_eq_mul, ← Finset.mul_sum, sum_Icc_two_mul, pow_succ]
  ring

private lemma moebius_four_eq_zero : μ 4 = 0 := by
  simpa using ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (k := 2) (by decide)

private lemma moebius_six_eq_one : μ 6 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 2) (n := 3) (by decide)
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three] at h
  norm_num at h; exact h

private def ninePairs : Finset (ℕ × ℕ) :=
  {(2, 2), (3, 3), (4, 2), (5, 5), (6, 2), (6, 3), (6, 6), (8, 2), (10, 2)}

private lemma sPairs_mid_eq_ninePairs {w : ℕ} (hw : 11 ≤ w) :
    (sPairs w).filter (fun pd ↦ 1 ≤ pd.1 - pd.1 / pd.2 ∧ pd.1 - pd.1 / pd.2 ≤ 5) = ninePairs := by
  have hμ2 : μ 2 ≠ 0 := by rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]; decide
  have hμ3 : μ 3 ≠ 0 := by rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]; decide
  have hμ5 : μ 5 ≠ 0 := by rw [ArithmeticFunction.moebius_apply_prime (by decide)]; decide
  have hμ6 : μ 6 ≠ 0 := by rw [moebius_six_eq_one]; decide
  ext ⟨p, d⟩
  rw [Finset.mem_filter, sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨⟨hp1, _⟩, ⟨hd1, _⟩⟩, ⟨hdvd, _⟩, hμ⟩, hm1, hm5⟩
    dsimp only at hdvd hμ hm1 hm5
    rw [← mul_pred_eq_sub hdvd] at hm1 hm5
    set q := p / d
    have hp_eq : q * d = p := Nat.div_mul_cancel hdvd
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hp1 hdvd) hd1
    have hd2 : 2 ≤ d := by
      by_contra hlt; rw [show d - 1 = 0 by omega, mul_zero] at hm1; omega
    have hd6 : d ≤ 6 := by
      have : 1 * (d - 1) ≤ q * (d - 1) := Nat.mul_le_mul_right _ hq1
      omega
    have hq5 : q ≤ 5 := by
      have : q * 1 ≤ q * (d - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hd4 : d ≠ 4 := fun h4 ↦ hμ (h4 ▸ moebius_four_eq_zero)
    simp only [ninePairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    interval_cases d
    · interval_cases q <;> omega
    · have : q ≤ 2 := by omega
      interval_cases q <;> omega
    · exact absurd rfl hd4
    · omega
    · omega
  · intro hmem
    simp only [ninePairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by decide, by decide⟩, ?_⟩,
        by decide, by decide⟩ <;> assumption

private lemma sum_zero_add_mid_eq_X_add_Y (σ : ℕ) {w : ℕ} (hw : 11 ≤ w) :
    (∑ pd ∈ (sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = 0), pairContrib σ w pd.1 pd.2) +
      (∑ pd ∈ (sPairs w).filter (fun pd ↦ 1 ≤ pd.1 - pd.1 / pd.2 ∧ pd.1 - pd.1 / pd.2 ≤ 5),
        pairContrib σ w pd.1 pd.2) =
    tildeDeltaX σ w + tildeDeltaY σ w := by
  rw [sum_sPairs_zero, sPairs_mid_eq_ninePairs hw, ninePairs]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [pairContrib, show 2 ≤ w by omega, show 3 ≤ w by omega, show 4 ≤ w by omega,
    show 5 ≤ w by omega, show 6 ≤ w by omega, show 8 ≤ w by omega, show 10 ≤ w by omega,
    ↓reduceIte, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5), moebius_six_eq_one]
  norm_num only
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 11 := ⟨w - 11, by omega⟩
  rw [tildeDeltaX_def, tildeDeltaY_def,
    show m + 11 - 1 = (m + 6) + 4 by omega, show m + 11 - 2 = (m + 6) + 3 by omega,
    show m + 11 - 3 = (m + 6) + 2 by omega, show m + 11 - 4 = (m + 6) + 1 by omega,
    show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega,
    show m + 11 - 8 = m + 3 by omega, show m + 11 - 10 = m + 1 by omega,
    show m + 11 = (m + 6) + 5 by omega, show m + 5 = (m + 1) + 4 by omega,
    show m + 3 = (m + 1) + 2 by omega, show m + 6 = (m + 1) + 5 by omega]
  push_cast; simp only [pow_add]; ring

/-- Exact $X + Y + Z$ decomposition of $\tilde{\Delta}_\sigma(w)$ for all $w \ge 11$. -/
theorem tildeDelta_eq_X_add_Y_add_Z (σ : ℕ) {w : ℕ} (hw : 11 ≤ w) :
    tildeDelta σ w = tildeDeltaX σ w + tildeDeltaY σ w + tildeDeltaZ σ w := by
  rw [tildeDelta_eq_sum_sPairs, ← sum_zero_add_mid_eq_X_add_Y σ hw, tildeDeltaZ_eq]
  have hdisj01 : Disjoint ((sPairs w).filter fun pd ↦ pd.1 - pd.1 / pd.2 = 0)
      ((sPairs w).filter fun pd ↦ 1 ≤ pd.1 - pd.1 / pd.2 ∧ pd.1 - pd.1 / pd.2 ≤ 5) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hdisj012 : Disjoint (((sPairs w).filter fun pd ↦ pd.1 - pd.1 / pd.2 = 0) ∪
      ((sPairs w).filter fun pd ↦ 1 ≤ pd.1 - pd.1 / pd.2 ∧ pd.1 - pd.1 / pd.2 ≤ 5))
      ((sPairs w).filter fun pd ↦ 6 ≤ pd.1 - pd.1 / pd.2) := by
    rw [Finset.disjoint_left]; intro x hx h2
    have h6 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp hx with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hunion : (((sPairs w).filter fun pd ↦ pd.1 - pd.1 / pd.2 = 0) ∪
      ((sPairs w).filter fun pd ↦ 1 ≤ pd.1 - pd.1 / pd.2 ∧ pd.1 - pd.1 / pd.2 ≤ 5)) ∪
      ((sPairs w).filter fun pd ↦ 6 ≤ pd.1 - pd.1 / pd.2) = sPairs w := by
    ext pd
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun h ↦ ?_⟩
    set m := pd.1 - pd.1 / pd.2
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exact Or.inl (Or.inl ⟨h, hm0⟩)
    · rcases le_or_gt m 5 with hm5 | hm6
      · exact Or.inl (Or.inr ⟨h, hmpos, hm5⟩)
      · exact Or.inr ⟨h, hm6⟩
  rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012, hunion]

/-- Coefficient $y_1(\sigma) = \sigma^{-1} - 2\sigma^{-2} + 3\sigma^{-3}$ in
$Y = (y_1 w - y_2)\sigma^{w-1}$. -/
def deltaY1 (σ : ℕ) : ℚ := 1 / (σ : ℚ) - 2 / (σ : ℚ) ^ 2 + 3 / (σ : ℚ) ^ 3

/-- Definitional unfolding of `deltaY1`. -/
theorem deltaY1_def (σ : ℕ) :
    deltaY1 σ = 1 / (σ : ℚ) - 2 / (σ : ℚ) ^ 2 + 3 / (σ : ℚ) ^ 3 := by rfl

/-- Coefficient $y_2(\sigma) = 4\sigma^{-1} - 20\sigma^{-2} + 30\sigma^{-3} + 8\sigma^{-4}$ in
$Y = (y_1 w - y_2)\sigma^{w-1}$. -/
def deltaY2 (σ : ℕ) : ℚ :=
  4 / (σ : ℚ) - 20 / (σ : ℚ) ^ 2 + 30 / (σ : ℚ) ^ 3 + 8 / (σ : ℚ) ^ 4

/-- Definitional unfolding of `deltaY2`. -/
theorem deltaY2_def (σ : ℕ) :
    deltaY2 σ = 4 / (σ : ℚ) - 20 / (σ : ℚ) ^ 2 + 30 / (σ : ℚ) ^ 3 + 8 / (σ : ℚ) ^ 4 := by rfl

private lemma tildeDeltaY_eq_y1_y2 {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 11 ≤ w) :
    tildeDeltaY σ w = (deltaY1 σ * (w : ℚ) - deltaY2 σ) * (σ : ℚ) ^ (w - 1) := by
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 11 := ⟨w - 11, by omega⟩
  rw [tildeDeltaY_def, deltaY1_def, deltaY2_def,
    show m + 11 - 1 = (m + 6) + 4 by omega, show m + 11 - 2 = (m + 6) + 3 by omega,
    show m + 11 - 3 = (m + 6) + 2 by omega, show m + 11 - 4 = (m + 6) + 1 by omega,
    show m + 11 - 5 = m + 6 by omega]
  simp only [pow_add]; field_simp; ring

private lemma deltaY1_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < deltaY1 σ := by
  let t : ℚ := (σ : ℚ) - 2
  have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : (σ : ℚ) = t + 2 := by dsimp [t]; ring
  have h : deltaY1 σ = ((t + 1) ^ 2 + 2) / (t + 2) ^ 3 := by
    rw [deltaY1_def, hs]; field_simp; ring
  rw [h]; positivity

private lemma deltaY2_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < deltaY2 σ := by
  let t : ℚ := (σ : ℚ) - 2
  have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : (σ : ℚ) = t + 2 := by dsimp [t]; ring
  have h : deltaY2 σ = (4 * t ^ 3 + (2 * t - 1 / 2) ^ 2 + 79 / 4) / (t + 2) ^ 4 := by
    rw [deltaY2_def, hs]; field_simp; ring
  rw [h]; positivity

private lemma tildeDeltaY_bounds {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 11 ≤ w) :
    (deltaY1 σ - deltaY2 σ / 11) * (w : ℚ) * (σ : ℚ) ^ (w - 1) ≤ tildeDeltaY σ w ∧
      tildeDeltaY σ w < deltaY1 σ * (w : ℚ) * (σ : ℚ) ^ (w - 1) := by
  rw [tildeDeltaY_eq_y1_y2 hσ hw]
  have hy2 : 0 < deltaY2 σ := deltaY2_pos hσ
  have hpow : (0 : ℚ) < (σ : ℚ) ^ (w - 1) := by positivity
  have hw11 : (11 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  refine ⟨mul_le_mul_of_nonneg_right ?_ hpow.le, ?_⟩
  · have : (11 : ℚ) * deltaY2 σ ≤ (w : ℚ) * deltaY2 σ := mul_le_mul_of_nonneg_right hw11 hy2.le
    linarith
  · exact mul_lt_mul_of_pos_right (sub_lt_self _ hy2) hpow

/-- Tail bound coefficient $z(\sigma) = \frac{6\sigma^{-2} - 5\sigma^{-3}}{2(\sigma - 1)^2}$
controlling $|Z|$ for $m \ge 6$. -/
def deltaZConst (σ : ℕ) : ℚ := (6 / (σ : ℚ) ^ 2 - 5 / (σ : ℚ) ^ 3) / (2 * ((σ : ℚ) - 1) ^ 2)

/-- Definitional unfolding of `deltaZConst`. -/
theorem deltaZConst_def (σ : ℕ) :
    deltaZConst σ = (6 / (σ : ℚ) ^ 2 - 5 / (σ : ℚ) ^ 3) / (2 * ((σ : ℚ) - 1) ^ 2) := by rfl

private lemma deltaZConst_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < deltaZConst σ := by
  have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
  have hσ_ne : (σ : ℚ) ≠ 0 := by linarith
  have hs1_ne : (σ : ℚ) - 1 ≠ 0 := by linarith
  have h : deltaZConst σ = (6 * (σ : ℚ) - 5) / (2 * (σ : ℚ) ^ 3 * ((σ : ℚ) - 1) ^ 2) := by
    rw [deltaZConst_def]; field_simp
  rw [h]; exact div_pos (by linarith) (by positivity)

private lemma abs_pairContrib_le {σ w p d : ℕ} (hσ : 2 ≤ σ) (hmem : (p, d) ∈ sPairs w)
    (hm6 : 6 ≤ p - p / d) :
    |pairContrib σ w p d| ≤ (w : ℚ) * (σ : ℚ) ^ (w + 1 - (p - p / d)) := by
  rcases Finset.mem_filter.mp hmem with ⟨hprod, hd_div, hμ⟩
  dsimp only at hd_div hμ
  rcases Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1 with ⟨hp1, hpw1⟩
  have hq1 : 1 ≤ p / d :=
    Nat.div_pos (Nat.le_of_dvd hp1 (Nat.dvd_of_mem_divisors hd_div))
      (Nat.pos_of_mem_divisors hd_div)
  set m := p - p / d
  have habs_μ : |(μ d : ℚ)| = 1 := by
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hμ with h | h <;> simp [h]
  rw [pairContrib, abs_mul, abs_mul, habs_μ, one_mul, abs_of_nonneg (by positivity)]
  by_cases hpw : p ≤ w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpw h, abs_mul, abs_of_nonneg (by positivity)]
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 2 ≤ p by omega)
    have hpw_q : (p : ℚ) ≤ (w : ℚ) := by exact_mod_cast hpw
    have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
    have hL : |((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)| ≤
        (w : ℚ) * (σ : ℚ) := abs_le.mpr
      ⟨by have : 0 ≤ 2 * ((w : ℚ) - (p : ℚ)) * ((σ : ℚ) - 1) + (w : ℚ) + 2 * (σ : ℚ) := by
            nlinarith
          linarith,
        by have : 0 ≤ 2 * ((p : ℚ) - 1) * ((σ : ℚ) - 1) + ((w : ℚ) - 2) := by nlinarith
           linarith⟩
    calc (σ : ℚ) ^ (p / d) * ((σ : ℚ) ^ (w - p) *
            |((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)|)
        ≤ (σ : ℚ) ^ (p / d) * ((σ : ℚ) ^ (w - p) * ((w : ℚ) * (σ : ℚ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)
      _ = (w : ℚ) * ((σ : ℚ) ^ (p / d) * (σ : ℚ) ^ (w - p) * (σ : ℚ)) := by ring
      _ = (w : ℚ) * (σ : ℚ) ^ (w + 1 - m) := by rw [← pow_add, ← pow_succ]; congr 2; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpw, abs_neg, abs_of_nonneg (by positivity),
      show p / d = w + 1 - m by omega, mul_comm]

private lemma card_fiber_m_le (w : ℕ) {m : ℕ} (hm6 : 6 ≤ m) :
    (((sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m)).card : ℚ) ≤ (m : ℚ) / 2 := by
  let F := (sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m)
  let T : Finset ℕ := insert m ((Finset.Icc 1 (m / 2)).erase 3)
  have hmaps : ∀ pd ∈ F, pd.2 - 1 ∈ T := by
    rintro ⟨p, d⟩ hpd
    rcases Finset.mem_filter.mp hpd with ⟨hmem, hm_eq⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hd_div, hμ⟩
    dsimp only at hd_div hμ hm_eq
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
    have hdvd : d ∣ p := Nat.dvd_of_mem_divisors hd_div
    have hq1 : 1 ≤ p / d := Nat.div_pos (Nat.le_of_dvd hp1 hdvd) (Nat.pos_of_mem_divisors hd_div)
    have hmul : (p / d) * (d - 1) = m := (mul_pred_eq_sub hdvd).trans hm_eq
    have hd2 : 2 ≤ d := by
      by_contra hlt; rw [show d - 1 = 0 by omega, mul_zero] at hmul; omega
    have hd4 : d ≠ 4 := fun h4 ↦ hμ (h4 ▸ moebius_four_eq_zero)
    simp only [T, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
    rcases eq_or_lt_of_le hq1 with hq_eq | hq2
    · left; rw [← hq_eq, one_mul] at hmul; exact hmul
    · right; refine ⟨by omega, by omega, ?_⟩
      have : 2 * (d - 1) ≤ m := by nlinarith
      omega
  have hinj : Set.InjOn (fun pd : ℕ × ℕ ↦ pd.2 - 1) (F : Set (ℕ × ℕ)) := by
    rintro ⟨p₁, d₁⟩ h₁ ⟨p₂, d₂⟩ h₂ heq
    dsimp only at heq
    rcases Finset.mem_filter.mp h₁ with ⟨hm₁, heq₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨hm₂, heq₂⟩
    have hdvd₁ : d₁ ∣ p₁ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₁).2.1
    have hdvd₂ : d₂ ∣ p₂ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₂).2.1
    have hmul₁ : (p₁ / d₁) * (d₁ - 1) = m := (mul_pred_eq_sub hdvd₁).trans heq₁
    have hmul₂ : (p₂ / d₂) * (d₂ - 1) = m := (mul_pred_eq_sub hdvd₂).trans heq₂
    have hd₁2 : 2 ≤ d₁ := by
      by_contra h; rw [show d₁ - 1 = 0 by omega, mul_zero] at hmul₁; omega
    have hd_eq : d₁ = d₂ := by omega
    subst hd_eq
    have hq_eq : p₁ / d₁ = p₂ / d₁ :=
      Nat.eq_of_mul_eq_mul_right (by omega) (hmul₁.trans hmul₂.symm)
    exact Prod.ext (by rw [← Nat.div_mul_cancel hdvd₁, ← Nat.div_mul_cancel hdvd₂, hq_eq]) rfl
  have h1 : F.card ≤ T.card := Finset.card_le_card_of_injOn (fun pd ↦ pd.2 - 1) hmaps hinj
  have h2 : T.card ≤ 1 + ((Finset.Icc 1 (m / 2)).erase 3).card := by
    simpa only [Nat.add_comm] using Finset.card_insert_le m ((Finset.Icc 1 (m / 2)).erase 3)
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc] at h2
  have hq : (2 : ℚ) * (F.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 2 * F.card ≤ m by omega)
  linarith

private lemma geom_arith_tail_six (x : ℚ) (n : ℕ) :
    (1 - x) ^ 2 * ∑ m ∈ Finset.Ico 6 (6 + n), (m : ℚ) * x ^ (m - 1) =
      (6 * x ^ 5 - 5 * x ^ 6) -
        (((6 + n : ℕ) : ℚ) * x ^ (6 + n - 1) - (((6 + n : ℕ) : ℚ) - 1) * x ^ (6 + n)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    set M := 6 + n
    rw [show 6 + (n + 1) = M + 1 by omega, Finset.sum_Ico_succ_top (by omega : 6 ≤ M), mul_add, ih]
    have hpow1 : x ^ M = x ^ (M - 1) * x := by rw [← pow_succ]; congr 1; omega
    have hpow2 : x ^ (M + 1) = x ^ (M - 1) * x ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [Nat.add_sub_cancel, hpow1, hpow2]; push_cast; ring

private lemma abs_tildeDeltaZ_lt {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 11 ≤ w) :
    |tildeDeltaZ σ w| < deltaZConst σ * (w : ℚ) * (σ : ℚ) ^ (w - 1) := by
  let H := (sPairs w).filter (fun pd ↦ 6 ≤ pd.1 - pd.1 / pd.2)
  have hmaps : ∀ pd ∈ H, pd.1 - pd.1 / pd.2 ∈ Finset.Icc 6 w := fun pd hpd ↦ by
    rcases Finset.mem_filter.mp hpd with ⟨hmem, hm6⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hd_div, _⟩
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1 with ⟨hp1, hpw1⟩
    have hq1 : 1 ≤ pd.1 / pd.2 :=
      Nat.div_pos (Nat.le_of_dvd hp1 (Nat.dvd_of_mem_divisors hd_div))
        (Nat.pos_of_mem_divisors hd_div)
    exact Finset.mem_Icc.mpr ⟨hm6, by omega⟩
  have habs_le : |tildeDeltaZ σ w| ≤
      ∑ m ∈ Finset.Icc 6 w, ((m : ℚ) / 2) * (w : ℚ) * (σ : ℚ) ^ (w + 1 - m) := by
    rw [tildeDeltaZ_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm6 := (Finset.mem_Icc.mp hm).1
    have hfib_eq : H.filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m) =
        (sPairs w).filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m) := by
      ext pd; simp only [H, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩
    calc |∑ pd ∈ H.filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m), pairContrib σ w pd.1 pd.2|
        ≤ ∑ _pd ∈ H.filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m),
            (w : ℚ) * (σ : ℚ) ^ (w + 1 - m) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pd hpd ↦ by
            rcases Finset.mem_filter.mp hpd with ⟨hH, hm_eq⟩
            simpa [hm_eq] using abs_pairContrib_le hσ (Finset.mem_filter.mp hH).1 (by omega))
      _ = ((H.filter (fun pd ↦ pd.1 - pd.1 / pd.2 = m)).card : ℚ) *
            ((w : ℚ) * (σ : ℚ) ^ (w + 1 - m)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℚ) / 2) * ((w : ℚ) * (σ : ℚ) ^ (w + 1 - m)) := by
          rw [hfib_eq]; exact mul_le_mul_of_nonneg_right (card_fiber_m_le w hm6) (by positivity)
      _ = ((m : ℚ) / 2) * (w : ℚ) * (σ : ℚ) ^ (w + 1 - m) := by ring
  let x : ℚ := ((σ : ℚ))⁻¹
  have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℚ) < (σ : ℚ) := by linarith
  have hx_pos : 0 < x := inv_pos.mpr hσ_pos
  have hx_lt1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hrewrite : ∑ m ∈ Finset.Icc 6 w, ((m : ℚ) / 2) * (w : ℚ) * (σ : ℚ) ^ (w + 1 - m) =
      ((w : ℚ) * (σ : ℚ) ^ w / 2) * ∑ m ∈ Finset.Icc 6 w, (m : ℚ) * x ^ (m - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm6, hmw⟩
    have hpow : (σ : ℚ) ^ w * x ^ (m - 1) = (σ : ℚ) ^ (w + 1 - m) := by
      have hw_split : (σ : ℚ) ^ w = (σ : ℚ) ^ (w + 1 - m) * (σ : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hw_split, mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ_pos.ne', one_pow, mul_one]
    calc ((m : ℚ) / 2) * (w : ℚ) * (σ : ℚ) ^ (w + 1 - m)
        = ((w : ℚ) / 2) * (m : ℚ) * ((σ : ℚ) ^ w * x ^ (m - 1)) := by rw [hpow]; ring
      _ = ((w : ℚ) * (σ : ℚ) ^ w / 2) * ((m : ℚ) * x ^ (m - 1)) := by ring
  have htail_lt : ∑ m ∈ Finset.Icc 6 w, (m : ℚ) * x ^ (m - 1) <
      (6 * x ^ 5 - 5 * x ^ 6) / (1 - x) ^ 2 := by
    have hIcc : Finset.Icc 6 w = Finset.Ico 6 (6 + (w - 5)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hident := geom_arith_tail_six x (w - 5)
    rw [← hIcc, show 6 + (w - 5) = w + 1 by omega, Nat.add_sub_cancel] at hident
    have hrem_pos : 0 < ((w + 1 : ℕ) : ℚ) * x ^ w - (((w + 1 : ℕ) : ℚ) - 1) * x ^ (w + 1) := by
      have heq : ((w + 1 : ℕ) : ℚ) * x ^ w - (((w + 1 : ℕ) : ℚ) - 1) * x ^ (w + 1) =
          x ^ w * ((w : ℚ) * (1 - x) + 1) := by rw [pow_succ]; push_cast; ring
      rw [heq]; have : 0 < 1 - x := by linarith
      positivity
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith)), mul_comm]; linarith
  have hfinal_eq : ((w : ℚ) * (σ : ℚ) ^ w / 2) * ((6 * x ^ 5 - 5 * x ^ 6) / (1 - x) ^ 2) =
      deltaZConst σ * (w : ℚ) * (σ : ℚ) ^ (w - 1) := by
    have hw_pow : (σ : ℚ) ^ w = (σ : ℚ) ^ (w - 1) * (σ : ℚ) := by rw [← pow_succ]; congr 1; omega
    have hs1_ne : (σ : ℚ) - 1 ≠ 0 := by linarith
    have h1x_ne : 1 - x ≠ 0 := by linarith
    rw [hw_pow, deltaZConst_def]; dsimp only [x]; field_simp
  exact (habs_le.trans_eq hrewrite).trans_lt
    ((mul_lt_mul_of_pos_left htail_lt (by positivity)).trans_eq hfinal_eq)

/-- Explicit positive constant $C_\sigma' = 1 - (y_1(\sigma) + z(\sigma))$ in the upper bound on
$\Delta_\sigma(w)$ for $w \ge 11$. -/
def deltaConstPrime (σ : ℕ) : ℚ := 1 - (deltaY1 σ + deltaZConst σ)

/-- Definitional unfolding of `deltaConstPrime`. -/
theorem deltaConstPrime_def (σ : ℕ) :
    deltaConstPrime σ = 1 - (deltaY1 σ + deltaZConst σ) := by rfl

/-- Explicit positive constant $C_\sigma = 1 - (y_1(\sigma) - y_2(\sigma)/11 - z(\sigma))$ in the
lower bound on $\Delta_\sigma(w)$ for $w \ge 11$. -/
def deltaConstUpper (σ : ℕ) : ℚ := 1 - (deltaY1 σ - deltaY2 σ / 11 - deltaZConst σ)

/-- Definitional unfolding of `deltaConstUpper`. -/
theorem deltaConstUpper_def (σ : ℕ) :
    deltaConstUpper σ = 1 - (deltaY1 σ - deltaY2 σ / 11 - deltaZConst σ) := by rfl

/-- Strict positivity of `deltaConstPrime σ` for all $\sigma \ge 2$. -/
theorem deltaConstPrime_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < deltaConstPrime σ := by
  let t : ℚ := (σ : ℚ) - 2
  have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : (σ : ℚ) = t + 2 := by dsimp [t]; ring
  have ht2_ne : t + 2 ≠ 0 := by linarith
  have ht1_ne : (t + 2) - 1 ≠ 0 := by linarith
  have h : deltaConstPrime σ =
      (2 * t ^ 5 + 14 * t ^ 4 + 42 * t ^ 3 + 60 * t ^ 2 + 34 * t + 3) /
        (2 * (t + 2) ^ 3 * (t + 1) ^ 2) := by
    rw [deltaConstPrime_def, deltaY1_def, deltaZConst_def, hs, show (t + 2) - 1 = t + 1 by ring]
    field_simp; ring
  rw [h]; positivity

/-- Strict inequality `deltaConstPrime σ < deltaConstUpper σ` for $\sigma \ge 2$. -/
theorem deltaConstPrime_lt_deltaConstUpper {σ : ℕ} (hσ : 2 ≤ σ) :
    deltaConstPrime σ < deltaConstUpper σ := by
  rw [deltaConstPrime_def, deltaConstUpper_def]
  have hy2 := deltaY2_pos hσ; have hz := deltaZConst_pos hσ; linarith

/-- Strict positivity of `deltaConstUpper σ` for all $\sigma \ge 2$. -/
theorem deltaConstUpper_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < deltaConstUpper σ :=
  (deltaConstPrime_pos hσ).trans (deltaConstPrime_lt_deltaConstUpper hσ)

/-- Explicit two-sided bounds on $\Delta_\sigma(w)$ for $\sigma \ge 2$ and $w \ge 11$:
$$\frac{2\sigma + 6 - C_\sigma w}{(w + 1)(w + 2)}\,\sigma^{w-1} < \Delta_\sigma(w) <
  \frac{2\sigma + 6 - C_\sigma' w}{(w + 1)(w + 2)}\,\sigma^{w-1}.$$ -/
theorem deltaDev_bigw_bounds {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 11 ≤ w) :
    ((2 * (σ : ℚ) + 6 - deltaConstUpper σ * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
        (σ : ℚ) ^ (w - 1) < deltaDev σ w ∧
      deltaDev σ w <
        ((2 * (σ : ℚ) + 6 - deltaConstPrime σ * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
          (σ : ℚ) ^ (w - 1) := by
  obtain ⟨hY_lo, hY_hi⟩ := tildeDeltaY_bounds hσ hw
  obtain ⟨hZ_lo, hZ_hi⟩ := abs_lt.mp (abs_tildeDeltaZ_lt hσ hw)
  have hlo : (2 * (σ : ℚ) + 6 - deltaConstUpper σ * (w : ℚ)) * (σ : ℚ) ^ (w - 1) <
      tildeDelta σ w := by
    rw [tildeDelta_eq_X_add_Y_add_Z σ hw, tildeDeltaX_def, deltaConstUpper_def]; linarith
  have hhi : tildeDelta σ w <
      (2 * (σ : ℚ) + 6 - deltaConstPrime σ * (w : ℚ)) * (σ : ℚ) ^ (w - 1) := by
    rw [tildeDelta_eq_X_add_Y_add_Z σ hw, tildeDeltaX_def, deltaConstPrime_def]; linarith
  have hden : (0 : ℚ) < ((w : ℚ) + 1) * ((w : ℚ) + 2) := by positivity
  rw [deltaDev_eq_tildeDelta_div (by omega) w, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact ⟨(div_lt_div_iff_of_pos_right hden).mpr hlo, (div_lt_div_iff_of_pos_right hden).mpr hhi⟩

/-- Existential form of the two-sided bounds on `deltaDev σ w` for $\sigma \ge 2$ and $w \ge 11$. -/
theorem exists_consts_deltaDev_bigw {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ C C' : ℚ, 0 < C ∧ 0 < C' ∧ ∀ w : ℕ, 11 ≤ w →
      ((2 * (σ : ℚ) + 6 - C * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
          (σ : ℚ) ^ (w - 1) < deltaDev σ w ∧
        deltaDev σ w <
          ((2 * (σ : ℚ) + 6 - C' * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
            (σ : ℚ) ^ (w - 1) :=
  ⟨deltaConstUpper σ, deltaConstPrime σ, deltaConstUpper_pos hσ, deltaConstPrime_pos hσ,
    fun _ hw ↦ deltaDev_bigw_bounds hσ hw⟩

/-- Two-sided asymptotic bounds on `deviation σ k (w + 1) - deviation σ k w` for $\sigma \ge 2$,
$1 \le k$, and $11 \le w \le k - 1$. -/
theorem exists_consts_deviation_sub_bigw {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ C C' : ℚ, 0 < C ∧ 0 < C' ∧ ∀ k w : ℕ, 1 ≤ k → 11 ≤ w → w ≤ k - 1 →
      ((2 * (σ : ℚ) + 6 - C * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
          (σ : ℚ) ^ (w - 1) < deviation σ k (w + 1) - deviation σ k w ∧
        deviation σ k (w + 1) - deviation σ k w <
          ((2 * (σ : ℚ) + 6 - C' * (w : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2))) *
            (σ : ℚ) ^ (w - 1) := by
  refine ⟨deltaConstUpper σ, deltaConstPrime σ, deltaConstUpper_pos hσ, deltaConstPrime_pos hσ,
    fun k w hk hw hwk ↦ ?_⟩
  rw [← deltaDev_eq_deviation_sub (by omega) (by omega)]
  exact deltaDev_bigw_bounds hσ hw

end BigWindowDeltaBounds

section HorizontalDensityFactorBehavior

/-- Baseline-plus-deviation identity for the density factor $\mathcal{DFR}_\sigma(k, w)$ when
$1 \le \sigma$ and $1 \le w \le k$:
$\mathcal{DFR}_\sigma(k, w) = 2 + \frac{(w + 1)\,\mathrm{dev}_\sigma(w)}{\sigma^{w+k}}$. -/
theorem densityFactor_eq_two_add {σ k w : ℕ} (hσ : 1 ≤ σ) (hw1 : 1 ≤ w) (hwk : w ≤ k) :
    densityFactor σ k w = 2 + ((w : ℚ) + 1) * devFormula σ w / (σ : ℚ) ^ (w + k) := by
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  rw [densityFactor_def, randDensity_eq_smallW_formula hσ hw1 hwk]; field_simp

/-- Small-window density-factor inequality: for $\sigma \ge 2$ and $2 \le w \le \min\{11, k\}$,
$\mathcal{DFR}_\sigma(k, w) > 2$. -/
theorem densityFactor_gt_two_of_le_eleven {σ k w : ℕ} (hσ : 2 ≤ σ) (hw2 : 2 ≤ w)
    (hw : w ≤ min 11 k) : 2 < densityFactor σ k w := by
  have hdev := devFormula_pos_of_two_le_le_eleven hσ hw2 (le_trans hw (Nat.min_le_left _ _))
  rw [densityFactor_eq_two_add (by omega) (by omega) (le_trans hw (Nat.min_le_right _ _))]
  have : 0 < ((w : ℚ) + 1) * devFormula σ w / (σ : ℚ) ^ (w + k) := by positivity
  linarith

private def deltaNegStart (σ : ℕ) : ℕ :=
  max 11 (Nat.ceil ((2 * (2 * (σ : ℚ) + 6)) / deltaConstPrime σ))

private lemma neg_deltaDev_step_bounds {σ t : ℕ} (hσ : 2 ≤ σ) (ht : deltaNegStart σ ≤ t) :
    (deltaConstPrime σ / (4 * (σ : ℚ))) * ((σ : ℚ) ^ t / (t : ℚ)) ≤ -deltaDev σ t ∧
      -deltaDev σ t ≤ (deltaConstUpper σ / (σ : ℚ)) * ((σ : ℚ) ^ t / (t : ℚ)) := by
  have ht11 : 11 ≤ t := le_trans (Nat.le_max_left _ _) ht
  have ht_ceil : Nat.ceil ((2 * (2 * (σ : ℚ) + 6)) / deltaConstPrime σ) ≤ t :=
    le_trans (Nat.le_max_right _ _) ht
  have hcp_pos := deltaConstPrime_pos hσ
  have hcu_pos := deltaConstUpper_pos hσ
  obtain ⟨hlo, hhi⟩ := deltaDev_bigw_bounds hσ ht11
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : (0 : ℚ) < (σ : ℚ) := by positivity
  have hpow_split : (σ : ℚ) ^ t = (σ : ℚ) ^ (t - 1) * (σ : ℚ) := by
    rw [← pow_succ]; congr 1; omega
  have hceil_q : (2 * (2 * (σ : ℚ) + 6)) / deltaConstPrime σ ≤ (t : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht_ceil)
  have hhalf : (deltaConstPrime σ / 2) * (t : ℚ) ≤
      deltaConstPrime σ * (t : ℚ) - (2 * (σ : ℚ) + 6) := by
    have := (div_le_iff₀ hcp_pos).mp hceil_q; linarith
  have hden_hi : ((t : ℚ) + 1) * ((t : ℚ) + 2) ≤ 2 * (t : ℚ) ^ 2 := by
    have : (11 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht11
    nlinarith
  have hden_lo : (t : ℚ) ^ 2 ≤ ((t : ℚ) + 1) * ((t : ℚ) + 2) := by nlinarith
  constructor
  · have hhalf_nn : 0 ≤ (deltaConstPrime σ / 2) * (t : ℚ) := by positivity
    have h1 : (((deltaConstPrime σ / 2) * (t : ℚ)) / (2 * (t : ℚ) ^ 2)) * (σ : ℚ) ^ (t - 1) ≤
        ((deltaConstPrime σ * (t : ℚ) - (2 * (σ : ℚ) + 6)) / (((t : ℚ) + 1) * ((t : ℚ) + 2))) *
          (σ : ℚ) ^ (t - 1) :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ (by linarith) hhalf (by positivity) hden_hi) (by positivity)
    have h2 : -(((2 * (σ : ℚ) + 6 - deltaConstPrime σ * (t : ℚ)) /
          (((t : ℚ) + 1) * ((t : ℚ) + 2))) * (σ : ℚ) ^ (t - 1)) =
        ((deltaConstPrime σ * (t : ℚ) - (2 * (σ : ℚ) + 6)) /
          (((t : ℚ) + 1) * ((t : ℚ) + 2))) * (σ : ℚ) ^ (t - 1) := by ring
    have h3 : (deltaConstPrime σ / (4 * (σ : ℚ))) * ((σ : ℚ) ^ t / (t : ℚ)) =
        (((deltaConstPrime σ / 2) * (t : ℚ)) / (2 * (t : ℚ) ^ 2)) * (σ : ℚ) ^ (t - 1) := by
      rw [hpow_split]; field_simp; ring
    linarith
  · have h1 : -(((2 * (σ : ℚ) + 6 - deltaConstUpper σ * (t : ℚ)) /
          (((t : ℚ) + 1) * ((t : ℚ) + 2))) * (σ : ℚ) ^ (t - 1)) =
        ((deltaConstUpper σ * (t : ℚ) - (2 * (σ : ℚ) + 6)) /
          (((t : ℚ) + 1) * ((t : ℚ) + 2))) * (σ : ℚ) ^ (t - 1) := by ring
    have h2 : ((deltaConstUpper σ * (t : ℚ) - (2 * (σ : ℚ) + 6)) /
          (((t : ℚ) + 1) * ((t : ℚ) + 2))) * (σ : ℚ) ^ (t - 1) ≤
        ((deltaConstUpper σ * (t : ℚ)) / (t : ℚ) ^ 2) * (σ : ℚ) ^ (t - 1) :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ (by positivity) (by linarith) (by positivity) hden_lo) (by positivity)
    have h3 : ((deltaConstUpper σ * (t : ℚ)) / (t : ℚ) ^ 2) * (σ : ℚ) ^ (t - 1) =
        (deltaConstUpper σ / (σ : ℚ)) * ((σ : ℚ) ^ t / (t : ℚ)) := by
      rw [hpow_split]; field_simp
    linarith

private lemma sq_le_two_pow {w : ℕ} (hw : 4 ≤ w) : w ^ 2 ≤ 2 ^ w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction m with
  | zero => decide
  | succ m ih =>
    calc (4 + (m + 1)) ^ 2 ≤ 2 * (4 + m) ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ (4 + m) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (4 + (m + 1)) := by rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ']

private lemma sum_pow_div_le {σ a w : ℕ} (hσ : 2 ≤ σ) (ha : 3 ≤ a) (haw : a ≤ w) :
    ∑ t ∈ Finset.Ico a w, (σ : ℚ) ^ t / (t : ℚ) ≤ 2 * ((σ : ℚ) ^ w / (w : ℚ)) := by
  have hstep : ∀ t ∈ Finset.Ico a w,
      (σ : ℚ) ^ t / (t : ℚ) ≤
        2 * ((σ : ℚ) ^ (t + 1) / ((t : ℚ) + 1) - (σ : ℚ) ^ t / (t : ℚ)) := fun t ht ↦ by
    have ht3 : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast le_trans ha (Finset.mem_Ico.mp ht).1
    have hs2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
    have ht_pos : (0 : ℚ) < (t : ℚ) := by linarith
    have ht1_pos : (0 : ℚ) < (t : ℚ) + 1 := by linarith
    rw [pow_succ]
    have hdiff : 2 * ((σ : ℚ) ^ t * (σ : ℚ) / ((t : ℚ) + 1) - (σ : ℚ) ^ t / (t : ℚ)) -
        (σ : ℚ) ^ t / (t : ℚ) =
        (σ : ℚ) ^ t * (2 * (σ : ℚ) * (t : ℚ) - 3 * ((t : ℚ) + 1)) /
          ((t : ℚ) * ((t : ℚ) + 1)) := by field_simp; ring
    have hnn : 0 ≤ (σ : ℚ) ^ t * (2 * (σ : ℚ) * (t : ℚ) - 3 * ((t : ℚ) + 1)) /
        ((t : ℚ) * ((t : ℚ) + 1)) :=
      div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
    linarith
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.Ico a (a + m),
      ((σ : ℚ) ^ (t + 1) / ((t : ℚ) + 1) - (σ : ℚ) ^ t / (t : ℚ)) =
      (σ : ℚ) ^ (a + m) / ((a + m : ℕ) : ℚ) - (σ : ℚ) ^ a / (a : ℚ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      push_cast; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le haw
  calc ∑ t ∈ Finset.Ico a (a + m), (σ : ℚ) ^ t / (t : ℚ)
      ≤ 2 * ∑ t ∈ Finset.Ico a (a + m),
          ((σ : ℚ) ^ (t + 1) / ((t : ℚ) + 1) - (σ : ℚ) ^ t / (t : ℚ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ = 2 * ((σ : ℚ) ^ (a + m) / ((a + m : ℕ) : ℚ) - (σ : ℚ) ^ a / (a : ℚ)) := by rw [htele m]
    _ ≤ 2 * ((σ : ℚ) ^ (a + m) / ((a + m : ℕ) : ℚ)) := by
        have : (0 : ℚ) ≤ (σ : ℚ) ^ a / (a : ℚ) := by positivity
        linarith

/-- Explicit threshold $w_\sigma' \ge 12$ above which $\mathrm{dev}_\sigma(w) < 0$ and
$-\mathrm{dev}_\sigma(w) = \Theta(\sigma^w / w)$. -/
def horizUpperThreshold (σ : ℕ) : ℕ :=
  max (deltaNegStart σ + 1)
    (Nat.ceil ((2 * (σ : ℚ) * |devFormula σ (deltaNegStart σ)|) /
      (deltaConstPrime σ / (4 * (σ : ℚ)))) + 1)

/-- Explicit positive lower constant $K_1(\sigma) > 0$ satisfying
$K_1(\sigma)\,\sigma^w / w \le -\mathrm{dev}_\sigma(w)$ for $w \ge w_\sigma'$. -/
def horizDevLowerConst (σ : ℕ) : ℚ := deltaConstPrime σ / (8 * (σ : ℚ) ^ 2)

/-- Explicit positive upper constant $K_2(\sigma) > 0$ satisfying
$-\mathrm{dev}_\sigma(w) \le K_2(\sigma)\,\sigma^w / w$ for $w \ge w_\sigma'$. -/
def horizDevUpperConst (σ : ℕ) : ℚ := horizDevLowerConst σ + 2 * (deltaConstUpper σ / (σ : ℚ))

private lemma horizUpperThreshold_ge_twelve (σ : ℕ) : 12 ≤ horizUpperThreshold σ := by
  have : 11 ≤ deltaNegStart σ := Nat.le_max_left _ _
  have : deltaNegStart σ + 1 ≤ horizUpperThreshold σ := Nat.le_max_left _ _
  omega

private lemma horizDevLowerConst_pos {σ : ℕ} (hσ : 2 ≤ σ) : 0 < horizDevLowerConst σ := by
  rw [horizDevLowerConst]; have := deltaConstPrime_pos hσ; positivity

/-- Two-sided $\Theta(\sigma^w / w)$ bounds on $-\mathrm{dev}_\sigma(w)$ for all $\sigma \ge 2$ and
$w \ge \mathrm{horizUpperThreshold}\ \sigma$. -/
theorem neg_devFormula_bounds {σ w : ℕ} (hσ : 2 ≤ σ) (hw : horizUpperThreshold σ ≤ w) :
    horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ)) ≤ -devFormula σ w ∧
      -devFormula σ w ≤ horizDevUpperConst σ * ((σ : ℚ) ^ w / (w : ℚ)) := by
  have hT11 : 11 ≤ deltaNegStart σ := Nat.le_max_left _ _
  have hTw1 : deltaNegStart σ + 1 ≤ w := le_trans (Nat.le_max_left _ _) hw
  have hw_ceil : Nat.ceil ((2 * (σ : ℚ) * |devFormula σ (deltaNegStart σ)|) /
      (deltaConstPrime σ / (4 * (σ : ℚ)))) + 1 ≤ w := le_trans (Nat.le_max_right _ _) hw
  set T := deltaNegStart σ
  set A₁ := deltaConstPrime σ / (4 * (σ : ℚ))
  set A₂ := deltaConstUpper σ / (σ : ℚ)
  have hsplit : -devFormula σ w = -devFormula σ T + ∑ t ∈ Finset.Ico T w, (-deltaDev σ t) := by
    rw [devFormula_eq_sum_deltaDev σ (w := w) (by omega),
      devFormula_eq_sum_deltaDev σ (w := T) (by omega),
      ← Finset.sum_Ico_consecutive (f := deltaDev σ) (by omega : 1 ≤ T) (by omega : T ≤ w),
      Finset.sum_neg_distrib]
    ring
  have hA₁_pos : 0 < A₁ := by have := deltaConstPrime_pos hσ; dsimp [A₁]; positivity
  have hw_pos : (0 : ℚ) < (w : ℚ) := Nat.cast_pos.mpr (by omega)
  have hw_le_pow_div : (w : ℚ) ≤ (σ : ℚ) ^ w / (w : ℚ) := by
    have hsq_q : (w : ℚ) ^ 2 ≤ (σ : ℚ) ^ w := by
      exact_mod_cast (sq_le_two_pow (by omega)).trans (Nat.pow_le_pow_left hσ w)
    rw [le_div_iff₀ hw_pos]; linarith
  have hB₀ : |devFormula σ T| ≤ horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ)) := by
    have h1 : (2 * (σ : ℚ) * |devFormula σ T|) / A₁ ≤ (w : ℚ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hw_ceil)
    have h3 := (div_le_iff₀ hA₁_pos).mp (h1.trans hw_le_pow_div)
    have h2σ : (0 : ℚ) < 2 * (σ : ℚ) := by positivity
    rw [show horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ)) =
        ((σ : ℚ) ^ w / (w : ℚ) * A₁) / (2 * (σ : ℚ)) by
      dsimp [horizDevLowerConst, A₁]; field_simp; ring]
    exact (le_div_iff₀ h2σ).mpr (by linarith)
  obtain ⟨habs_lo, habs_hi⟩ := abs_le.mp hB₀
  constructor
  · have hlast_le : -deltaDev σ (w - 1) ≤ ∑ t ∈ Finset.Ico T w, (-deltaDev σ t) :=
      Finset.single_le_sum (fun t ht ↦ le_trans (by positivity)
        (neg_deltaDev_step_bounds hσ (Finset.mem_Ico.mp ht).1).1)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hlast_lo := (neg_deltaDev_step_bounds hσ (by omega : T ≤ w - 1)).1
    have hw_pow : (σ : ℚ) ^ w = (σ : ℚ) ^ (w - 1) * (σ : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    have hw1_pos : (0 : ℚ) < ((w - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (σ : ℚ) ^ (w - 1) / (w : ℚ) ≤ (σ : ℚ) ^ (w - 1) / ((w - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) hw1_pos (by exact_mod_cast Nat.sub_le w 1)
    have hstep_dom : 2 * (horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ))) ≤
        A₁ * ((σ : ℚ) ^ (w - 1) / ((w - 1 : ℕ) : ℚ)) := by
      have heq : 2 * (horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ))) =
          A₁ * ((σ : ℚ) ^ (w - 1) / (w : ℚ)) := by
        have : (σ : ℚ) ≠ 0 := by positivity
        rw [hw_pow]; dsimp [horizDevLowerConst, A₁]; field_simp; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hdiv hA₁_pos.le
    have hsum_lo := hstep_dom.trans (hlast_lo.trans hlast_le)
    rw [hsplit]; linarith
  · have hsum_hi : ∑ t ∈ Finset.Ico T w, (-deltaDev σ t) ≤
        2 * A₂ * ((σ : ℚ) ^ w / (w : ℚ)) :=
      calc ∑ t ∈ Finset.Ico T w, (-deltaDev σ t)
          ≤ A₂ * ∑ t ∈ Finset.Ico T w, ((σ : ℚ) ^ t / (t : ℚ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun t ht ↦
              (neg_deltaDev_step_bounds hσ (Finset.mem_Ico.mp ht).1).2
        _ ≤ A₂ * (2 * ((σ : ℚ) ^ w / (w : ℚ))) :=
            mul_le_mul_of_nonneg_left (sum_pow_div_le hσ (by omega) (by omega))
              (by have := deltaConstUpper_pos hσ; dsimp [A₂]; positivity)
        _ = 2 * A₂ * ((σ : ℚ) ^ w / (w : ℚ)) := by ring
    have hexpand : horizDevUpperConst σ * ((σ : ℚ) ^ w / (w : ℚ)) =
        horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ)) + 2 * A₂ * ((σ : ℚ) ^ w / (w : ℚ)) := by
      rw [horizDevUpperConst]; dsimp [A₂]; ring
    rw [hsplit, hexpand]; linarith

private lemma isTheta_of_rat_bounds {f g : ℕ → ℚ} {c₁ c₂ : ℚ} {N : ℕ}
    (hc₁ : 0 < c₁) (hg_nn : ∀ w ≥ N, 0 ≤ g w)
    (hb : ∀ w ≥ N, c₁ * g w ≤ f w ∧ f w ≤ c₂ * g w) :
    (fun w : ℕ ↦ (f w : ℝ)) =Θ[Filter.atTop] (fun w : ℕ ↦ (g w : ℝ)) := by
  have hc₁_r : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
  constructor
  · refine Asymptotics.IsBigO.of_bound (c₂ : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with w hw
    obtain ⟨hlo, hhi⟩ := hb w hw
    have hf_nn : (0 : ℝ) ≤ (f w : ℝ) := by
      exact_mod_cast le_trans (mul_nonneg hc₁.le (hg_nn w hw)) hlo
    have hg_r : (0 : ℝ) ≤ (g w : ℝ) := by exact_mod_cast hg_nn w hw
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_r]
    exact_mod_cast hhi
  · refine Asymptotics.IsBigO.of_bound (1 / (c₁ : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with w hw
    obtain ⟨hlo, _⟩ := hb w hw
    have hg_r : (0 : ℝ) ≤ (g w : ℝ) := by exact_mod_cast hg_nn w hw
    have hlo_r : (c₁ : ℝ) * (g w : ℝ) ≤ (f w : ℝ) := by exact_mod_cast hlo
    rw [Real.norm_of_nonneg hg_r, Real.norm_of_nonneg (le_trans (by positivity) hlo_r)]
    exact (le_div_iff₀' hc₁_r).mpr hlo_r |>.trans_eq (by ring)

/-- Asymptotic $-\Delta_\sigma(w) = \Theta(\sigma^w / w)$ as $w \to \infty$ for $\sigma \ge 2$. -/
theorem neg_deltaDev_isTheta {σ : ℕ} (hσ : 2 ≤ σ) :
    (fun w : ℕ ↦ ((-deltaDev σ w : ℚ) : ℝ)) =Θ[Filter.atTop]
      (fun w : ℕ ↦ (σ : ℝ) ^ w / (w : ℝ)) := by
  have hθ := isTheta_of_rat_bounds (f := fun w ↦ -deltaDev σ w)
    (g := fun w ↦ (σ : ℚ) ^ w / (w : ℚ)) (N := deltaNegStart σ)
    (c₁ := deltaConstPrime σ / (4 * (σ : ℚ))) (c₂ := deltaConstUpper σ / (σ : ℚ))
    (by have := deltaConstPrime_pos hσ; positivity)
    (fun w _ ↦ by positivity) (fun w hw ↦ neg_deltaDev_step_bounds hσ hw)
  simpa using hθ

/-- Asymptotic $-\mathrm{dev}_\sigma(w) = \Theta(\sigma^w / w)$ as $w \to \infty$ for fixed
$\sigma \ge 2$. -/
theorem neg_devFormula_isTheta {σ : ℕ} (hσ : 2 ≤ σ) :
    (fun w : ℕ ↦ ((-devFormula σ w : ℚ) : ℝ)) =Θ[Filter.atTop]
      (fun w : ℕ ↦ (σ : ℝ) ^ w / (w : ℝ)) := by
  have hθ := isTheta_of_rat_bounds (f := fun w ↦ -devFormula σ w)
    (g := fun w ↦ (σ : ℚ) ^ w / (w : ℚ)) (N := horizUpperThreshold σ)
    (horizDevLowerConst_pos hσ) (fun w _ ↦ by positivity)
    (fun w hw ↦ neg_devFormula_bounds hσ hw)
  simpa using hθ

/-- For $\sigma \ge 2$ and $\mathrm{horizUpperThreshold}\ \sigma \le w \le k$, the density factor
satisfies $\mathcal{DFR}_\sigma(k, w) < 2$. -/
theorem densityFactor_lt_two_of_ge_threshold {σ k w : ℕ} (hσ : 2 ≤ σ)
    (hw : horizUpperThreshold σ ≤ w) (hwk : w ≤ k) :
    densityFactor σ k w < 2 := by
  have hw12 : 12 ≤ w := le_trans (horizUpperThreshold_ge_twelve σ) hw
  have hlo := (neg_devFormula_bounds hσ hw).1
  have hK₁ := horizDevLowerConst_pos hσ
  have hneg : devFormula σ w < 0 := by
    have : 0 < horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ)) := by positivity
    linarith
  rw [densityFactor_eq_two_add (by omega) (by omega) hwk]
  have : ((w : ℚ) + 1) * devFormula σ w / (σ : ℚ) ^ (w + k) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) (by positivity)
  linarith

/-- Two-sided $\Theta(1 / (w\sigma^k))$ bounds on the expected density baseline gap
$\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w)$ throughout $\mathrm{horizUpperThreshold}\ \sigma \le
w \le k$. -/
theorem randDensity_baseline_gap_bounds {σ k w : ℕ} (hσ : 2 ≤ σ)
    (hw : horizUpperThreshold σ ≤ w) (hwk : w ≤ k) :
    horizDevLowerConst σ / ((w : ℚ) * (σ : ℚ) ^ k) ≤ 2 / ((w : ℚ) + 1) - randDensity σ k w ∧
      2 / ((w : ℚ) + 1) - randDensity σ k w ≤
        horizDevUpperConst σ / ((w : ℚ) * (σ : ℚ) ^ k) := by
  have hw12 : 12 ≤ w := le_trans (horizUpperThreshold_ge_twelve σ) hw
  obtain ⟨hlo, hhi⟩ := neg_devFormula_bounds hσ hw
  have hgap : 2 / ((w : ℚ) + 1) - randDensity σ k w =
      (-devFormula σ w) / ((σ : ℚ) ^ w * (σ : ℚ) ^ k) := by
    rw [randDensity_eq_smallW_formula (by omega) (by omega) hwk, pow_add]; ring
  have hpow_pos : (0 : ℚ) < (σ : ℚ) ^ w * (σ : ℚ) ^ k := by positivity
  have hσw_ne : (σ : ℚ) ^ w ≠ 0 := by positivity
  rw [hgap]
  exact ⟨(by field_simp : horizDevLowerConst σ / ((w : ℚ) * (σ : ℚ) ^ k) =
      (horizDevLowerConst σ * ((σ : ℚ) ^ w / (w : ℚ))) / ((σ : ℚ) ^ w * (σ : ℚ) ^ k)).trans_le
      (div_le_div_of_nonneg_right hlo hpow_pos.le),
    (div_le_div_of_nonneg_right hhi hpow_pos.le).trans_eq (by field_simp)⟩

/-- Repaired two-sided $\Theta(1 / \sigma^k)$ bounds on the density-factor gap
$2 - \mathcal{DFR}_\sigma(k, w)$ throughout $\mathrm{horizUpperThreshold}\ \sigma \le w \le k$. -/
theorem densityFactor_gap_bounds {σ k w : ℕ} (hσ : 2 ≤ σ) (hw : horizUpperThreshold σ ≤ w)
    (hwk : w ≤ k) :
    horizDevLowerConst σ / (σ : ℚ) ^ k ≤ 2 - densityFactor σ k w ∧
      2 - densityFactor σ k w ≤ (2 * horizDevUpperConst σ) / (σ : ℚ) ^ k := by
  have hw12 : 12 ≤ w := le_trans (horizUpperThreshold_ge_twelve σ) hw
  obtain ⟨hlo, hhi⟩ := randDensity_baseline_gap_bounds hσ hw hwk
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  have hrel : 2 - densityFactor σ k w =
      ((w : ℚ) + 1) * (2 / ((w : ℚ) + 1) - randDensity σ k w) := by
    rw [densityFactor_def]; field_simp
  have hw_pos : (0 : ℚ) < (w : ℚ) := by positivity
  have hw_hi : (w : ℚ) + 1 ≤ 2 * (w : ℚ) := by
    have : (12 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw12
    linarith
  have hK₁ := horizDevLowerConst_pos hσ
  have hK₂ : 0 < horizDevUpperConst σ := by
    rw [horizDevUpperConst]; have := deltaConstUpper_pos hσ; positivity
  rw [hrel]
  constructor
  · calc horizDevLowerConst σ / (σ : ℚ) ^ k
        = (w : ℚ) * (horizDevLowerConst σ / ((w : ℚ) * (σ : ℚ) ^ k)) := by field_simp
      _ ≤ ((w : ℚ) + 1) * (horizDevLowerConst σ / ((w : ℚ) * (σ : ℚ) ^ k)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ((w : ℚ) + 1) * (2 / ((w : ℚ) + 1) - randDensity σ k w) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc ((w : ℚ) + 1) * (2 / ((w : ℚ) + 1) - randDensity σ k w)
        ≤ ((w : ℚ) + 1) * (horizDevUpperConst σ / ((w : ℚ) * (σ : ℚ) ^ k)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ (2 * (w : ℚ)) * (horizDevUpperConst σ / ((w : ℚ) * (σ : ℚ) ^ k)) :=
          mul_le_mul_of_nonneg_right hw_hi (by positivity)
      _ = (2 * horizDevUpperConst σ) / (σ : ℚ) ^ k := by field_simp

/-- Main horizontal behavior theorem for $\mathcal{DFR}_\sigma(k, w)$ in $w \le k$ ($\sigma \ge 2$):
(i) $\mathcal{DFR}_\sigma(k, w) > 2$ for $2 \le w \le \min\{w_\sigma, k\}$ ($w_\sigma \ge 11$);
(ii) $\mathcal{DFR}_\sigma(k, w) < 2$, $\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w) =
\Theta(1 / (w\sigma^k))$, and $2 - \mathcal{DFR}_\sigma(k, w) = \Theta(1 / \sigma^k)$ for
$w_\sigma' \le w \le k$ ($w_\sigma' \ge 11$). -/
theorem horizontal_densityFactor_behavior {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ (wSmall wBig : ℕ) (c₁ c₂ c₁' c₂' : ℚ),
      11 ≤ wSmall ∧ 11 ≤ wBig ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c₁' ∧ c₁' ≤ c₂' ∧
      (∀ k w : ℕ, 2 ≤ w → w ≤ min wSmall k → 2 < densityFactor σ k w) ∧
      (∀ k w : ℕ, wBig ≤ w → w ≤ k →
        densityFactor σ k w < 2 ∧
        c₁ / ((w : ℚ) * (σ : ℚ) ^ k) ≤ 2 / ((w : ℚ) + 1) - randDensity σ k w ∧
        2 / ((w : ℚ) + 1) - randDensity σ k w ≤ c₂ / ((w : ℚ) * (σ : ℚ) ^ k) ∧
        c₁' / (σ : ℚ) ^ k ≤ 2 - densityFactor σ k w ∧
        2 - densityFactor σ k w ≤ c₂' / (σ : ℚ) ^ k) := by
  have hK₁ := horizDevLowerConst_pos hσ
  have hcu := deltaConstUpper_pos hσ
  have hle : horizDevLowerConst σ ≤ horizDevUpperConst σ := by
    rw [horizDevUpperConst]
    have : (0 : ℚ) ≤ 2 * (deltaConstUpper σ / (σ : ℚ)) := by positivity
    linarith
  refine ⟨11, horizUpperThreshold σ, horizDevLowerConst σ, horizDevUpperConst σ,
    horizDevLowerConst σ, 2 * horizDevUpperConst σ, le_rfl,
    le_trans (by decide : 11 ≤ 12) (horizUpperThreshold_ge_twelve σ), hK₁, hle, hK₁,
    by linarith, fun k w hw2 hwm ↦ densityFactor_gt_two_of_le_eleven hσ hw2 hwm,
    fun k w hw hwk ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := randDensity_baseline_gap_bounds hσ hw hwk
  obtain ⟨hf1, hf2⟩ := densityFactor_gap_bounds hσ hw hwk
  exact ⟨densityFactor_lt_two_of_ge_threshold hσ hw hwk, hr1, hr2, hf1, hf2⟩

private lemma not_diag_densityFactor_gap_le {σ : ℕ} (hσ : 2 ≤ σ) (N : ℕ) {C : ℚ} (_hC : 0 < C)
    (hbound : ∀ w : ℕ, N ≤ w → 2 - densityFactor σ w w ≤ C / ((w : ℚ) * (σ : ℚ) ^ w)) : False := by
  have hK₁ := horizDevLowerConst_pos hσ
  let w := max N (max (horizUpperThreshold σ) (Nat.ceil (C / horizDevLowerConst σ) + 1))
  have hw_th : horizUpperThreshold σ ≤ w := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hw_ceil : Nat.ceil (C / horizDevLowerConst σ) + 1 ≤ w :=
    le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hlo := (densityFactor_gap_bounds hσ hw_th le_rfl).1
  have hhi := hbound w (Nat.le_max_left _ _)
  have hw_pos : (0 : ℚ) < (w : ℚ) := by
    have : 12 ≤ w := le_trans (horizUpperThreshold_ge_twelve σ) hw_th
    positivity
  have hw_gt : C / horizDevLowerConst σ < (w : ℚ) := by
    have h1 := Nat.le_ceil (C / horizDevLowerConst σ)
    have h2 : (Nat.ceil (C / horizDevLowerConst σ) : ℚ) + 1 ≤ (w : ℚ) := by exact_mod_cast hw_ceil
    linarith
  have hC_lt : C / (w : ℚ) < horizDevLowerConst σ := by
    rw [div_lt_iff₀ hw_pos]; have := (div_lt_iff₀ hK₁).mp hw_gt; linarith
  have hstrict : C / ((w : ℚ) * (σ : ℚ) ^ w) < horizDevLowerConst σ / (σ : ℚ) ^ w := by
    rw [show C / ((w : ℚ) * (σ : ℚ) ^ w) = (C / (w : ℚ)) / (σ : ℚ) ^ w by ring]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr hC_lt
  linarith

/-- Genuine-carrier refutation of the unscaled $O(1 / (w\sigma^k))$ upper bound on
$2 - \mathcal{DFR}_\sigma(k, w)$: for every $\sigma \ge 2$, no threshold $w' \ge 11$ and constant
$C > 0$ can satisfy $2 - \mathcal{DFR}_\sigma(k, w) \le C / (w\sigma^k)$ for all $w' \le w \le k$.
-/
theorem not_densityFactor_gap_le_div_w_pow {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ ∃ (w' : ℕ) (C : ℚ), 11 ≤ w' ∧ 0 < C ∧
      ∀ w k : ℕ, w' ≤ w → w ≤ k →
        2 - densityFactor σ k w ≤ C / ((w : ℚ) * (σ : ℚ) ^ k) := by
  rintro ⟨w', C, _, hC, hbound⟩
  exact not_diag_densityFactor_gap_le hσ w' hC fun w hw ↦ hbound w w hw le_rfl

/-- Along $k = w$, $2 - \mathcal{DFR}_\sigma(w, w)$ is not $O(1 / (w\sigma^w))$ as $w \to \infty$
for any $\sigma \ge 2$. -/
theorem not_densityFactor_diag_isBigO_div_w_pow {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun w : ℕ ↦ ((2 - densityFactor σ w w : ℚ) : ℝ)) =O[Filter.atTop]
        (fun w : ℕ ↦ 1 / ((w : ℝ) * (σ : ℝ) ^ w)) := by
  intro hO
  obtain ⟨c, hc_pos, hev⟩ := Asymptotics.isBigO_iff'.mp hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := exists_nat_gt c
  have hm_pos : (0 : ℚ) < (m : ℚ) := by
    have : (0 : ℝ) < (m : ℝ) := hc_pos.trans hm
    exact_mod_cast this
  refine not_diag_densityFactor_gap_le hσ (max N (horizUpperThreshold σ)) hm_pos fun w hw ↦ ?_
  have hK₁_r : (0 : ℝ) < (horizDevLowerConst σ : ℝ) := by
    exact_mod_cast horizDevLowerConst_pos hσ
  have hlo_r : (horizDevLowerConst σ : ℝ) / (σ : ℝ) ^ w ≤ ((2 - densityFactor σ w w : ℚ) : ℝ) := by
    exact_mod_cast (densityFactor_gap_bounds hσ (le_trans (Nat.le_max_right _ _) hw) le_rfl).1
  have hStep := hN w (le_trans (Nat.le_max_left _ _) hw)
  rw [Real.norm_of_nonneg (le_trans (by positivity) hlo_r),
    Real.norm_of_nonneg (by positivity)] at hStep
  have hStep_m : (((2 - densityFactor σ w w : ℚ)) : ℝ) ≤
      (((m : ℚ) / ((w : ℚ) * (σ : ℚ) ^ w) : ℚ) : ℝ) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      hStep.trans (mul_le_mul_of_nonneg_right hm.le (by positivity))
  exact_mod_cast hStep_m

end HorizontalDensityFactorBehavior

end Papers.arxiv_2410_16968
