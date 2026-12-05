module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02343.OptimalStrategies

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases

/-!
# 2-Asset Staircase Market Data and Consistent Pricing Measure

This module constructs the explicit 2-asset staircase financial market (`ceMarginals`,
`ceOption`, `cePrice`, `ceTarget`) and its consistent staircase measure `ceOptimalMeasure`,
establishing marginal probability normalization (`instIsProbabilityMeasureCeMarginals`),
nonnegativity of option prices (`cePrice_nonneg`), consistency (`ceOptimalMeasure_mem`), and
absence of uniform strong arbitrage (`ce_not_existsUniformStrongArbitrage`) under standard Lean
axioms. See `Papers.arxiv-2404.02343.StaircaseCoercivity` for derivative portfolio coercivity and
`Papers.arxiv-2404.02343.StaircaseCounterexample` for dual optimality, refutation of primal
attainment over `C_b(ℝ)`, and attainment in the relaxed Borel strategy class.

## Main declarations

* `Papers.arxiv_2404_02343.ceX` and `Papers.arxiv_2404_02343.ceY`: staircase atom coordinates
  `1 / (n + 1)` and `n`.
* `Papers.arxiv_2404_02343.ceMarginals`, `Papers.arxiv_2404_02343.ceOption`,
  `Papers.arxiv_2404_02343.cePrice`, and `Papers.arxiv_2404_02343.ceTarget`: the 2-asset
  staircase market data and bounded continuous target payoff.
* `Papers.arxiv_2404_02343.ceOptimalMeasure`,
  `Papers.arxiv_2404_02343.ceOptimalMeasure_mem`, and
  `Papers.arxiv_2404_02343.ce_not_existsUniformStrongArbitrage`: consistent staircase measure and
  absence of uniform strong arbitrage.

## Source correspondence

Supports the counterexample analysis for Section 3 (`\label{sec:optimal}`, lines 775–789) of
`main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

See `Papers.arxiv-2404.02343.StaircaseCounterexample` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Staircase Coordinates and Geometric Series Identities -/

/-- First coordinate atom `ceX n = 1 / (n + 1)` of the 2-asset staircase market. -/
def ceX (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

/-- Definitional equation for the first staircase coordinate `ceX`. -/
theorem ceX_def (n : ℕ) : ceX n = 1 / ((n + 1 : ℕ) : ℝ) := by rfl

/-- Second coordinate atom `ceY n = n` of the 2-asset staircase market. -/
def ceY (n : ℕ) : ℝ := (n : ℝ)

/-- Definitional equation for the second staircase coordinate `ceY`. -/
theorem ceY_def (n : ℕ) : ceY n = (n : ℝ) := by rfl

/-- Every first staircase coordinate `ceX n` is strictly positive. -/
theorem ceX_pos (n : ℕ) : 0 < ceX n := by
  rw [ceX_def]
  positivity

/-- Every first staircase coordinate `ceX n` is bounded above by `1`. -/
theorem ceX_le_one (n : ℕ) : ceX n ≤ 1 := by
  rw [ceX_def]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact div_le_one_of_le₀ h1 (by positivity)

/-- From index `n + 1` onward, `ceX (n + 1)` is bounded above by `1 / 2`. -/
theorem ceX_succ_le_half (n : ℕ) : ceX (n + 1) ≤ 1 / 2 := by
  rw [ceX_def]
  have h2 : (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- Injectivity of the first staircase coordinate sequence `ceX`. -/
theorem ceX_inj {m n : ℕ} (h : ceX m = ceX n) : m = n := by
  have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [ceX_def, ceX_def, div_eq_div_iff hpos1.ne' hpos2.ne', one_mul, one_mul] at h
  have hnat : (m + 1 : ℕ) = n + 1 := by exact_mod_cast h.symm
  omega

/-- Injectivity of the second staircase coordinate sequence `ceY`. -/
theorem ceY_inj {m n : ℕ} (h : ceY m = ceY n) : m = n := by
  rw [ceY_def, ceY_def] at h
  exact_mod_cast h

private lemma ceX_abs_sub_ge {m n : ℕ} (hmn : m ≠ n) :
    1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤ |ceX m - ceX n| := by
  rw [ceX_def, ceX_def]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hn_pos : 0 < n := Nat.zero_lt_of_ne_zero (by omega)
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    have hlt' : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hlt)
    rw [abs_of_pos (sub_pos.mpr hlt')]
    have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hm_le
    have h2 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤
        1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_sub_div (1 : ℝ) 1 hn0 hn1]
      have hnum : (1 : ℝ) * ((n + 1 : ℕ) : ℝ) - (n : ℝ) * 1 = 1 := by push_cast; ring
      rw [hnum]
      have hpos : (0 : ℝ) < (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
      refine div_le_div_of_nonneg_left zero_le_one hpos ?_
      push_cast
      nlinarith
    linarith
  · exact absurd rfl hmn
  · have hm_ge : ((n + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 ≤ m + 1)
    have hlt' : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hgt)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt')]
    have h1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)) hm_ge
    have h2 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_sub_div (1 : ℝ) 1 hn1 hn2, one_mul, mul_one]
      push_cast
      ring
    linarith

private lemma nat_cast_abs_sub_ge_one {m n : ℕ} (hmn : m ≠ n) :
    (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  have hne : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmn)
  exact_mod_cast Int.one_le_abs hne

private lemma ce_ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

private lemma ce_ennreal_eq_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

/-! ### Marginals, Traded Option, and Option Price -/

/-- Marginal probability distributions `ceMarginals : Fin 2 → Measure ℝ` for the 2-asset
staircase market: `ceMarginals 0` places mass `1 / 3` at `1` and `(1 / 3) * (1 / 2) ^ n`
at `1 / (n + 2)`, while `ceMarginals 1` places mass `(1 / 2) * (1 / 2) ^ n` at `n`. -/
def ceMarginals : Fin 2 → Measure ℝ
  | 0 => ((1 / 3 : ℝ≥0∞) • Measure.dirac 1) +
      Measure.sum fun n : ℕ ↦
        ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (1 / ((n + 2 : ℕ) : ℝ))
  | 1 => Measure.sum fun n : ℕ ↦
      ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (n : ℝ)

/-- Explicit formula for the first marginal distribution `ceMarginals 0`. -/
theorem ceMarginals_zero :
    ceMarginals 0 = ((1 / 3 : ℝ≥0∞) • Measure.dirac 1) +
      Measure.sum fun n : ℕ ↦
        ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) •
          Measure.dirac (1 / ((n + 2 : ℕ) : ℝ)) := by rfl

/-- Explicit formula for the second marginal distribution `ceMarginals 1`. -/
theorem ceMarginals_one :
    ceMarginals 1 = Measure.sum fun n : ℕ ↦
      ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (n : ℝ) := by rfl

private lemma ce_tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
  rw [ENNReal.tsum_geometric]
  norm_num

/-- Each marginal `ceMarginals j` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCeMarginals : ∀ j, IsProbabilityMeasure (ceMarginals j)
  | 0 => ⟨by
    simp only [ceMarginals_zero, add_apply, Measure.sum_apply _ MeasurableSet.univ,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
    rw [← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
      ENNReal.toReal_mul]
    norm_num⟩
  | 1 => ⟨by
    simp only [ceMarginals_one, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
    rw [← ENNReal.toReal_eq_one_iff]
    simp⟩

/-- Traded multi-asset derivative `ceOption : Fin 1 → ((Fin 2 → ℝ) →ᵇ ℝ)` with localized spikes
at `![1, 2]` (weight `+1`) and `![1, 3]` (weight `-1`). -/
def ceOption : Fin 1 → ((Fin 2 → ℝ) →ᵇ ℝ) :=
  fun _ ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 2|)) -
      max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 3|)), by fun_prop⟩ 2
    (fun x y ↦ by
      have hbd (z : Fin 2 → ℝ) (c : ℝ) :
          0 ≤ max 0 (1 - 4 * (|z 0 - 1| + |z 1 - c|)) ∧
            max 0 (1 - 4 * (|z 0 - 1| + |z 1 - c|)) ≤ 1 :=
        ⟨le_max_left _ _,
          max_le zero_le_one (by linarith [abs_nonneg (z 0 - 1), abs_nonneg (z 1 - c)])⟩
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      exact abs_le.mpr ⟨by linarith [hbd x 2, hbd x 3, hbd y 2, hbd y 3],
        by linarith [hbd x 2, hbd x 3, hbd y 2, hbd y 3]⟩)

/-- Pointwise evaluation formula for the traded option `ceOption 0`. -/
@[simp]
theorem ceOption_apply (x : Fin 2 → ℝ) :
    ceOption 0 x = max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 2|)) -
      max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 3|)) := by rfl

/-- `ceOption 0` vanishes whenever the first coordinate satisfies `x 0 ≤ 1 / 2`. -/
theorem ceOption_eq_zero_of_le_half {x : Fin 2 → ℝ} (hx : x 0 ≤ 1 / 2) :
    ceOption 0 x = 0 := by
  have h1 : 1 / 2 ≤ |x 0 - 1| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hm (c : ℝ) : max 0 (1 - 4 * (|x 0 - 1| + |x 1 - c|)) = 0 :=
    max_eq_left (by linarith [abs_nonneg (x 1 - c)])
  simp only [ceOption_apply, hm 2, hm 3, sub_self]

/-- `ceOption 0` vanishes whenever the second coordinate satisfies `x 1 ≤ 1`. -/
theorem ceOption_eq_zero_of_le_one {x : Fin 2 → ℝ} (hx : x 1 ≤ 1) :
    ceOption 0 x = 0 := by
  have h1 : 1 ≤ |x 1 - 2| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have h2 : 2 ≤ |x 1 - 3| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hm1 : max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 2|)) = 0 :=
    max_eq_left (by linarith [abs_nonneg (x 0 - 1)])
  have hm2 : max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 3|)) = 0 :=
    max_eq_left (by linarith [abs_nonneg (x 0 - 1)])
  simp only [ceOption_apply, hm1, hm2, sub_self]

/-- `ceOption 0` vanishes whenever the second coordinate satisfies `4 ≤ x 1`. -/
theorem ceOption_eq_zero_of_ge_four {x : Fin 2 → ℝ} (hx : 4 ≤ x 1) :
    ceOption 0 x = 0 := by
  have h1 : 2 ≤ |x 1 - 2| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 1 ≤ |x 1 - 3| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hm1 : max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 2|)) = 0 :=
    max_eq_left (by linarith [abs_nonneg (x 0 - 1)])
  have hm2 : max 0 (1 - 4 * (|x 0 - 1| + |x 1 - 3|)) = 0 :=
    max_eq_left (by linarith [abs_nonneg (x 0 - 1)])
  simp only [ceOption_apply, hm1, hm2, sub_self]

/-- Traded option price `cePrice : Fin 1 → ℝ` equal to `0`. -/
def cePrice : Fin 1 → ℝ := fun _ ↦ 0

/-- Pointwise evaluation formula for `cePrice`. -/
@[simp]
theorem cePrice_apply (i : Fin 1) : cePrice i = 0 := by rfl

/-- Every traded option in the staircase market has nonnegative initial price. -/
theorem cePrice_nonneg : ∀ i, 0 ≤ cePrice i := fun i ↦ by simp

/-! ### Bounded Continuous Staircase Target Payoff -/

private def ceTargetTerm1 (n : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  max 0 (1 - (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |x 0 - ceX n| + 4 * |x 1 - ceY n|))

private def ceTargetTerm2 (k : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  2 * max 0 (1 - (4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * |x 0 - ceX (2 * k + 1)| +
    4 * |x 1 - ceY (2 * k)|))

private lemma ceTargetTerm1_nonneg (n : ℕ) (x : Fin 2 → ℝ) : 0 ≤ ceTargetTerm1 n x :=
  le_max_left _ _

private lemma ceTargetTerm1_le_one (n : ℕ) (x : Fin 2 → ℝ) : ceTargetTerm1 n x ≤ 1 := by
  refine max_le zero_le_one ?_
  have h1 : 0 ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |x 0 - ceX n| := by positivity
  linarith [abs_nonneg (x 1 - ceY n)]

private lemma ceTargetTerm2_nonneg (k : ℕ) (x : Fin 2 → ℝ) : 0 ≤ ceTargetTerm2 k x :=
  mul_nonneg (by norm_num) (le_max_left _ _)

private lemma ceTargetTerm2_le_two (k : ℕ) (x : Fin 2 → ℝ) : ceTargetTerm2 k x ≤ 2 := by
  have hle : max 0 (1 - (4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * |x 0 - ceX (2 * k + 1)| +
      4 * |x 1 - ceY (2 * k)|)) ≤ 1 := by
    refine max_le zero_le_one ?_
    have h1 : 0 ≤ 4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * |x 0 - ceX (2 * k + 1)| := by positivity
    linarith [abs_nonneg (x 1 - ceY (2 * k))]
  unfold ceTargetTerm2
  linarith

private lemma ceTargetTerm1_eq_zero_of_abs {n : ℕ} {x : Fin 2 → ℝ}
    (h : 1 / 4 ≤ |x 1 - ceY n|) : ceTargetTerm1 n x = 0 := by
  refine max_eq_left ?_
  have h1 : 0 ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |x 0 - ceX n| := by positivity
  linarith

private lemma ceTargetTerm2_eq_zero_of_abs {k : ℕ} {x : Fin 2 → ℝ}
    (h : 1 / 4 ≤ |x 1 - ceY (2 * k)|) : ceTargetTerm2 k x = 0 := by
  refine mul_eq_zero_of_right 2 (max_eq_left ?_)
  have h1 : 0 ≤ 4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * |x 0 - ceX (2 * k + 1)| := by positivity
  linarith

private lemma ceTargetTerm1_unique {m n : ℕ} {x : Fin 2 → ℝ}
    (hm : ceTargetTerm1 m x ≠ 0) (hn : ceTargetTerm1 n x ≠ 0) : m = n := by
  by_contra hne
  have hm' : |x 1 - ceY m| < 1 / 4 := lt_of_not_ge fun h ↦ hm (ceTargetTerm1_eq_zero_of_abs h)
  have hn' : |x 1 - ceY n| < 1 / 4 := lt_of_not_ge fun h ↦ hn (ceTargetTerm1_eq_zero_of_abs h)
  have h1 := nat_cast_abs_sub_ge_one hne
  have htri : |(m : ℝ) - (n : ℝ)| ≤ |x 1 - (m : ℝ)| + |x 1 - (n : ℝ)| := by
    rw [abs_sub_comm (x 1) (m : ℝ)]
    have hsub : (m : ℝ) - (n : ℝ) = ((m : ℝ) - x 1) + (x 1 - (n : ℝ)) := by ring
    rw [hsub]
    exact abs_add_le _ _
  change |x 1 - (m : ℝ)| < 1 / 4 at hm'
  change |x 1 - (n : ℝ)| < 1 / 4 at hn'
  linarith

private lemma ceTargetTerm2_unique {k₁ k₂ : ℕ} {x : Fin 2 → ℝ}
    (hk₁ : ceTargetTerm2 k₁ x ≠ 0) (hk₂ : ceTargetTerm2 k₂ x ≠ 0) : k₁ = k₂ := by
  by_contra hne
  have hk₁' : |x 1 - ceY (2 * k₁)| < 1 / 4 :=
    lt_of_not_ge fun h ↦ hk₁ (ceTargetTerm2_eq_zero_of_abs h)
  have hk₂' : |x 1 - ceY (2 * k₂)| < 1 / 4 :=
    lt_of_not_ge fun h ↦ hk₂ (ceTargetTerm2_eq_zero_of_abs h)
  have h1 := nat_cast_abs_sub_ge_one (by omega : 2 * k₁ ≠ 2 * k₂)
  have htri : |((2 * k₁ : ℕ) : ℝ) - ((2 * k₂ : ℕ) : ℝ)| ≤
      |x 1 - ((2 * k₁ : ℕ) : ℝ)| + |x 1 - ((2 * k₂ : ℕ) : ℝ)| := by
    rw [abs_sub_comm (x 1) ((2 * k₁ : ℕ) : ℝ)]
    have hsub : ((2 * k₁ : ℕ) : ℝ) - ((2 * k₂ : ℕ) : ℝ) =
        (((2 * k₁ : ℕ) : ℝ) - x 1) + (x 1 - ((2 * k₂ : ℕ) : ℝ)) := by ring
    rw [hsub]
    exact abs_add_le _ _
  change |x 1 - ((2 * k₁ : ℕ) : ℝ)| < 1 / 4 at hk₁'
  change |x 1 - ((2 * k₂ : ℕ) : ℝ)| < 1 / 4 at hk₂'
  linarith

private lemma tsum_ceTargetTerm1_nonneg (x : Fin 2 → ℝ) : 0 ≤ ∑' n : ℕ, ceTargetTerm1 n x :=
  tsum_nonneg fun n ↦ ceTargetTerm1_nonneg n x

private lemma tsum_ceTargetTerm1_le_one (x : Fin 2 → ℝ) :
    (∑' n : ℕ, ceTargetTerm1 n x) ≤ 1 := by
  by_cases h : ∃ n, ceTargetTerm1 n x ≠ 0
  · obtain ⟨n₀, hn₀⟩ := h
    rw [tsum_eq_single n₀ fun n hn ↦ by_contra fun hne ↦ hn (ceTargetTerm1_unique hne hn₀)]
    exact ceTargetTerm1_le_one n₀ x
  · push Not at h
    simp [h]

private lemma tsum_ceTargetTerm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ ∑' k : ℕ, ceTargetTerm2 k x :=
  tsum_nonneg fun k ↦ ceTargetTerm2_nonneg k x

private lemma tsum_ceTargetTerm2_le_two (x : Fin 2 → ℝ) :
    (∑' k : ℕ, ceTargetTerm2 k x) ≤ 2 := by
  by_cases h : ∃ k, ceTargetTerm2 k x ≠ 0
  · obtain ⟨k₀, hk₀⟩ := h
    rw [tsum_eq_single k₀ fun k hk ↦ by_contra fun hne ↦ hk (ceTargetTerm2_unique hne hk₀)]
    exact ceTargetTerm2_le_two k₀ x
  · push Not at h
    simp [h]

private def ceTargetFun (x : Fin 2 → ℝ) : ℝ :=
  (∑' n : ℕ, ceTargetTerm1 n x) + ∑' k : ℕ, ceTargetTerm2 k x

private lemma abs_sub_ge_quarter_of_ge {a b c : ℝ} (hN : |b| + 2 < c) (hab : |a - b| < 1 / 2) :
    1 / 4 ≤ |a - c| := by
  have hsub : c - a = (c - b) - (a - b) := by ring
  rw [abs_sub_comm a c, hsub]
  have h1 : c - |b| - |a - b| ≤ |(c - b) - (a - b)| :=
    calc
      c - |b| - |a - b| ≤ (c - b) - |a - b| := by linarith [le_abs_self b]
      _ ≤ |c - b| - |a - b| := by linarith [le_abs_self (c - b)]
      _ ≤ |(c - b) - (a - b)| := abs_sub_abs_le_abs_sub _ _
  linarith

private lemma continuous_ceTargetFun : Continuous ceTargetFun := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨N, hN⟩ := exists_nat_gt (|x₀ 1| + 2)
  have hball : Metric.ball x₀ (1 / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by norm_num)
  have hcont : Continuous fun x : Fin 2 → ℝ ↦
      (∑ n ∈ Finset.range N, ceTargetTerm1 n x) +
        ∑ k ∈ Finset.range N, ceTargetTerm2 k x := by
    unfold ceTargetTerm1 ceTargetTerm2
    fun_prop
  refine hcont.continuousAt.congr (Filter.eventually_of_mem hball fun x hx ↦ ?_)
  have hx1 : |x 1 - x₀ 1| < 1 / 2 :=
    ((Real.dist_eq (x 1) (x₀ 1)).symm.trans_le (dist_le_pi_dist x x₀ 1)).trans_lt hx
  have h1 : ∀ n ∉ Finset.range N, ceTargetTerm1 n x = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    exact ceTargetTerm1_eq_zero_of_abs (abs_sub_ge_quarter_of_ge
      (hN.trans_le (by rw [ceY_def]; exact_mod_cast hn)) hx1)
  have h2 : ∀ k ∉ Finset.range N, ceTargetTerm2 k x = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    exact ceTargetTerm2_eq_zero_of_abs (abs_sub_ge_quarter_of_ge
      (hN.trans_le (by rw [ceY_def]; exact_mod_cast (by omega : N ≤ 2 * k))) hx1)
  simp only [ceTargetFun, tsum_eq_sum h1, tsum_eq_sum h2]

/-- Target bounded continuous payoff `ceTarget : (Fin 2 → ℝ) →ᵇ ℝ` with staircase spikes of
height `1` at `![ceX n, ceY n]` and height `2` at `![ceX (2 * k + 1), ceY (2 * k)]`. -/
def ceTarget : (Fin 2 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : Fin 2 → ℝ ↦
      (∑' n : ℕ, max 0 (1 - (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |x 0 - ceX n| +
        4 * |x 1 - ceY n|))) +
      ∑' k : ℕ, 2 * max 0 (1 - (4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 *
        |x 0 - ceX (2 * k + 1)| + 4 * |x 1 - ceY (2 * k)|)),
      continuous_ceTargetFun⟩ 3
    (fun x y ↦ by
      have hbd (z : Fin 2 → ℝ) : 0 ≤ ceTargetFun z ∧ ceTargetFun z ≤ 3 :=
        ⟨add_nonneg (tsum_ceTargetTerm1_nonneg z) (tsum_ceTargetTerm2_nonneg z), by
          unfold ceTargetFun; linarith [tsum_ceTargetTerm1_le_one z, tsum_ceTargetTerm2_le_two z]⟩
      rw [Real.dist_eq]
      change |ceTargetFun x - ceTargetFun y| ≤ 3
      exact abs_le.mpr ⟨by linarith [hbd x, hbd y], by linarith [hbd x, hbd y]⟩)

/-- Pointwise evaluation formula for `ceTarget`. -/
theorem ceTarget_apply (x : Fin 2 → ℝ) :
    ceTarget x =
      (∑' n : ℕ, max 0 (1 - (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |x 0 - ceX n| +
        4 * |x 1 - ceY n|))) +
      ∑' k : ℕ, 2 * max 0 (1 - (4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 *
        |x 0 - ceX (2 * k + 1)| + 4 * |x 1 - ceY (2 * k)|)) := by rfl

private lemma ceTarget_eq_fun (x : Fin 2 → ℝ) : ceTarget x = ceTargetFun x := rfl

/-- `ceTarget` is nonnegative everywhere on `ℝ²`. -/
theorem ceTarget_nonneg (x : Fin 2 → ℝ) : 0 ≤ ceTarget x :=
  add_nonneg (tsum_ceTargetTerm1_nonneg x) (tsum_ceTargetTerm2_nonneg x)

/-- `ceTarget` is bounded above by `3` everywhere on `ℝ²`. -/
theorem ceTarget_le_three (x : Fin 2 → ℝ) : ceTarget x ≤ 3 := by
  rw [ceTarget_eq_fun, ceTargetFun]
  linarith [tsum_ceTargetTerm1_le_one x, tsum_ceTargetTerm2_le_two x]

private lemma ceTargetTerm1_at_off {m n : ℕ} (hmn : m ≠ n) :
    ceTargetTerm1 n ![ceX m, ceY n] = 0 := by
  have hx := ceX_abs_sub_ge (m := m) (n := n) hmn
  have hbd : 1 ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * |ceX m - ceX n| := by
    have hle : (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by positivity
    calc
      (1 : ℝ) = (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) *
          (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by field_simp
      _ ≤ (4 * ((n + 2 : ℕ) : ℝ) ^ 2) * |ceX m - ceX n| :=
        mul_le_mul hle hx (by positivity) (by positivity)
  refine max_eq_left ?_
  have habs : 0 ≤ 4 * |(![ceX m, ceY n] : Fin 2 → ℝ) 1 - ceY n| := by positivity
  simp only [Matrix.cons_val_zero] at hbd ⊢
  linarith

private lemma ceTargetTerm2_at_off {m k : ℕ} (hmk : m ≠ 2 * k + 1) :
    ceTargetTerm2 k ![ceX m, ceY (2 * k)] = 0 := by
  have hx := ceX_abs_sub_ge (m := m) (n := 2 * k + 1) hmk
  have hbd : 1 ≤ 4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * |ceX m - ceX (2 * k + 1)| := by
    have hpos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) := by positivity
    have hle : (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) ≤
        4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    calc
      (1 : ℝ) = (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) *
          (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))) := by field_simp
      _ ≤ (4 * ((2 * k + 3 : ℕ) : ℝ) ^ 2) * |ceX m - ceX (2 * k + 1)| :=
        mul_le_mul hle (by simpa [add_assoc] using hx) (by positivity) (by positivity)
  refine mul_eq_zero_of_right 2 (max_eq_left ?_)
  have habs : 0 ≤ 4 * |(![ceX m, ceY (2 * k)] : Fin 2 → ℝ) 1 - ceY (2 * k)| := by positivity
  simp only [Matrix.cons_val_zero] at hbd ⊢
  linarith

private lemma tsum_ceTargetTerm1_grid_zero {m n : ℕ} (hmn : m ≠ n) :
    (∑' l : ℕ, ceTargetTerm1 l ![ceX m, ceY n]) = 0 := by
  have hz : ∀ l : ℕ, ceTargetTerm1 l ![ceX m, ceY n] = 0 := fun l ↦ by
    by_cases hl : l = n
    · subst hl; exact ceTargetTerm1_at_off hmn
    · refine ceTargetTerm1_eq_zero_of_abs ?_
      have hl' := nat_cast_abs_sub_ge_one (by omega : n ≠ l)
      change 1 / 4 ≤ |(n : ℝ) - (l : ℝ)|
      linarith
  simp_rw [hz, tsum_zero]

private lemma tsum_ceTargetTerm2_grid_zero {m n : ℕ} (hms : m ≠ n + 1) :
    (∑' k : ℕ, ceTargetTerm2 k ![ceX m, ceY n]) = 0 := by
  have hz : ∀ k : ℕ, ceTargetTerm2 k ![ceX m, ceY n] = 0 := fun k ↦ by
    by_cases hk : n = 2 * k
    · subst hk; exact ceTargetTerm2_at_off hms
    · refine ceTargetTerm2_eq_zero_of_abs ?_
      have hk' := nat_cast_abs_sub_ge_one hk
      change 1 / 4 ≤ |(n : ℝ) - ((2 * k : ℕ) : ℝ)|
      linarith
  simp_rw [hz, tsum_zero]

/-- On every diagonal staircase atom `![ceX n, ceY n]`, `ceTarget` equals `1`. -/
theorem ceTarget_at_diag (n : ℕ) : ceTarget ![ceX n, ceY n] = 1 := by
  rw [ceTarget_eq_fun, ceTargetFun, tsum_ceTargetTerm2_grid_zero (by omega), add_zero,
    tsum_eq_single n]
  · simp [ceTargetTerm1]
  · intro m hm
    by_contra hne
    exact hm (ceTargetTerm1_unique hne (by simp [ceTargetTerm1]))

/-- On shifted staircase atoms `![ceX (n + 1), ceY n]`, `ceTarget` equals `2` for even `n` and `0`
for odd `n`. -/
theorem ceTarget_at_shift (n : ℕ) :
    ceTarget ![ceX (n + 1), ceY n] = if Even n then 2 else 0 := by
  rw [ceTarget_eq_fun, ceTargetFun, tsum_ceTargetTerm1_grid_zero (by omega), zero_add]
  split_ifs with heven
  · obtain ⟨k₀, hk₀⟩ := heven
    have hn : n = 2 * k₀ := by omega
    rw [tsum_eq_single k₀]
    · simp [ceTargetTerm2, hn]
    · intro k hk
      refine ceTargetTerm2_eq_zero_of_abs ?_
      have h1' := nat_cast_abs_sub_ge_one (by omega : n ≠ 2 * k)
      change 1 / 4 ≤ |(n : ℝ) - ((2 * k : ℕ) : ℝ)|
      linarith
  · have hz : ∀ k : ℕ, ceTargetTerm2 k ![ceX (n + 1), ceY n] = 0 := fun k ↦ by
      refine ceTargetTerm2_eq_zero_of_abs ?_
      have h1' := nat_cast_abs_sub_ge_one (fun h ↦ heven ⟨k, by omega⟩ : n ≠ 2 * k)
      change 1 / 4 ≤ |(n : ℝ) - ((2 * k : ℕ) : ℝ)|
      linarith
    simp_rw [hz, tsum_zero]

/-- On even-level shifted atoms `![ceX (2 * k + 1), ceY (2 * k)]`, `ceTarget` equals `2`. -/
theorem ceTarget_at_diag_le_even (k : ℕ) :
    ceTarget ![ceX (2 * k + 1), ceY (2 * k)] = 2 := by
  simpa using ceTarget_at_shift (2 * k)

/-- On odd-level shifted atoms `![ceX (2 * k + 2), ceY (2 * k + 1)]`, `ceTarget` equals `0`. -/
theorem ceTarget_at_diag_le_odd (k : ℕ) :
    ceTarget ![ceX (2 * k + 2), ceY (2 * k + 1)] = 0 := by
  have hnot : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
  simpa [hnot] using ceTarget_at_shift (2 * k + 1)

/-- Off the two staircase diagonals `m = n` and `m = n + 1`, `ceTarget ![ceX m, ceY n]` vanishes.
-/
theorem ceTarget_at_off {m n : ℕ} (hmn : m ≠ n) (hms : m ≠ n + 1) :
    ceTarget ![ceX m, ceY n] = 0 := by
  rw [ceTarget_eq_fun, ceTargetFun, tsum_ceTargetTerm1_grid_zero hmn,
    tsum_ceTargetTerm2_grid_zero hms, add_zero]

/-! ### Consistent Staircase Measure and Absence of Arbitrage -/

/-- Optimal consistent pricing measure `ceOptimalMeasure` supported on the 2-asset staircase
`{![ceX n, ceY n]} ∪ {![ceX (n + 1), ceY n]}`. -/
def ceOptimalMeasure : Measure (Fin 2 → ℝ) :=
  (Measure.sum fun n : ℕ ↦
    ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) •
      Measure.dirac ![ceX n, ceY n]) +
  (Measure.sum fun n : ℕ ↦
    ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) •
      Measure.dirac ![ceX (n + 1), ceY n])

/-- Definitional decomposition of `ceOptimalMeasure` into diagonal and shifted Dirac series. -/
theorem ceOptimalMeasure_def :
    ceOptimalMeasure =
      (Measure.sum fun n : ℕ ↦
        ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) •
          Measure.dirac ![ceX n, ceY n]) +
      (Measure.sum fun n : ℕ ↦
        ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) •
          Measure.dirac ![ceX (n + 1), ceY n]) := by rfl

/-- `ceOptimalMeasure` belongs to `consistentMeasures ceMarginals ceOption cePrice`. -/
theorem ceOptimalMeasure_mem :
    ceOptimalMeasure ∈ consistentMeasures ceMarginals ceOption cePrice := by
  classical
  rw [mem_consistentMeasures_iff]
  have hprob : IsProbabilityMeasure ceOptimalMeasure := ⟨by
    simp only [ceOptimalMeasure_def, add_apply, Measure.sum_apply _ MeasurableSet.univ,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
    rw [← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (by norm_num))
        (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num⟩
  refine ⟨hprob, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> dsimp
    · ext s hs
      have hpre : MeasurableSet ((fun f : Fin 2 → ℝ ↦ f 0) ⁻¹' s) :=
        hs.preimage (measurable_pi_apply (0 : Fin 2))
      rw [Measure.map_apply (measurable_pi_apply (0 : Fin 2)) hs]
      simp only [ceOptimalMeasure_def, ceMarginals_zero, add_apply, Measure.sum_apply _ hpre,
        Measure.sum_apply _ hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs, Set.indicator_apply,
        Set.mem_preimage, Pi.one_apply, Matrix.cons_val_zero, ceX_def]
      rw [ce_ennreal_tsum_zero_add]
      simp only [zero_add, Nat.cast_one, div_one, pow_zero, mul_one]
      rw [add_assoc, ← tsum_add]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hcoeff : (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) + (1 / 6 : ℝ≥0∞) = 1 / 3 := by
        refine ce_ennreal_eq_of_toReal
          (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (by norm_num), by norm_num⟩)
          (by norm_num) ?_
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num),
          ENNReal.toReal_mul]
        norm_num
      have hidx : (n + 1 + 1 : ℕ) = n + 2 := by omega
      simp only [hidx]
      have hterm :
          (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) *
              (if (1 / ((n + 2 : ℕ) : ℝ)) ∈ s then (1 : ℝ≥0∞) else 0) +
            (1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n *
              (if (1 / ((n + 2 : ℕ) : ℝ)) ∈ s then (1 : ℝ≥0∞) else 0) =
          ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) + (1 / 6 : ℝ≥0∞)) *
            ((1 / 2 : ℝ≥0∞) ^ n *
              (if (1 / ((n + 2 : ℕ) : ℝ)) ∈ s then (1 : ℝ≥0∞) else 0)) := by
        rw [pow_succ']
        ring
      rw [hterm, hcoeff]
      ring
    · ext s hs
      have hpre : MeasurableSet ((fun f : Fin 2 → ℝ ↦ f 1) ⁻¹' s) :=
        hs.preimage (measurable_pi_apply (1 : Fin 2))
      rw [Measure.map_apply (measurable_pi_apply (1 : Fin 2)) hs]
      simp only [ceOptimalMeasure_def, ceMarginals_one, add_apply, Measure.sum_apply _ hpre,
        Measure.sum_apply _ hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs, Set.indicator_apply,
        Set.mem_preimage, Pi.one_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ceY_def]
      rw [← tsum_add]
      refine tsum_congr fun n ↦ ?_
      have hcoeff : (1 / 3 : ℝ≥0∞) + (1 / 6 : ℝ≥0∞) = 1 / 2 := by
        refine ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨by norm_num, by norm_num⟩)
          (by norm_num) ?_
        rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
        norm_num
      have hterm :
          (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n * (if (n : ℝ) ∈ s then (1 : ℝ≥0∞) else 0) +
            (1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n * (if (n : ℝ) ∈ s then (1 : ℝ≥0∞) else 0) =
          ((1 / 3 : ℝ≥0∞) + (1 / 6 : ℝ≥0∞)) *
            ((1 / 2 : ℝ≥0∞) ^ n * (if (n : ℝ) ∈ s then (1 : ℝ≥0∞) else 0)) := by
        ring
      rw [hterm, hcoeff]
      ring
  · fin_cases i
    let μ₁ : Measure (Fin 2 → ℝ) := Measure.sum fun n : ℕ ↦
      ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac ![ceX n, ceY n]
    let μ₂ : Measure (Fin 2 → ℝ) := Measure.sum fun n : ℕ ↦
      ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac ![ceX (n + 1), ceY n]
    have hfin₁ : IsFiniteMeasure μ₁ := ⟨by
      simp only [μ₁, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
      exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
    have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
      simp only [μ₂, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
      exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
    change ∫ x, ceOption 0 x ∂(μ₁ + μ₂) = cePrice 0
    rw [integral_add_measure ((ceOption 0).integrable μ₁) ((ceOption 0).integrable μ₂)]
    have hi₁ : ∫ x, ceOption 0 x ∂μ₁ = 0 := by
      rw [integral_sum_dirac fun n ↦ ENNReal.mul_ne_top (by norm_num) (by norm_num)]
      have hterm : ∀ n : ℕ, ceOption 0 ![ceX n, ceY n] = 0 := by
        intro n
        cases n with
        | zero => exact ceOption_eq_zero_of_le_one (by simp [ceY_def])
        | succ m => exact ceOption_eq_zero_of_le_half (ceX_succ_le_half m)
      simp_rw [hterm, smul_zero, tsum_zero]
    have hi₂ : ∫ x, ceOption 0 x ∂μ₂ = 0 := by
      rw [integral_sum_dirac fun n ↦ ENNReal.mul_ne_top (by norm_num) (by norm_num)]
      have hterm : ∀ n : ℕ, ceOption 0 ![ceX (n + 1), ceY n] = 0 := fun n ↦
        ceOption_eq_zero_of_le_half (ceX_succ_le_half n)
      simp_rw [hterm, smul_zero, tsum_zero]
    rw [hi₁, hi₂, add_zero, cePrice_apply]

/-- The 2-asset staircase market is free of uniform strong arbitrage. -/
theorem ce_not_existsUniformStrongArbitrage :
    ¬ ExistsUniformStrongArbitrage ceMarginals ceOption cePrice :=
  noArbitrage_of_mem ceOptimalMeasure_mem

end Papers.arxiv_2404_02343

end
