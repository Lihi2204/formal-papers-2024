module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. William Townes, "Exponential tilting of
   subweibull distributions", arXiv:2407.11386, https://arxiv.org/abs/2407.11386. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sub-Weibull Random Variables

This module formalizes the foundational theory of sub-Weibull random variables from
F. William Townes, *"Exponential tilting of subweibull distributions"* (`arXiv:2407.11386v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2407_11386.IsSubweibull`,
  `Papers.arxiv_2407_11386.IsStrictlySubweibull`,
  `Papers.arxiv_2407_11386.IsBroadlySubweibull`:
  sub-Weibull, strictly sub-Weibull, and broadly sub-Weibull predicates for exponent `q > 0`.
- `Papers.arxiv_2407_11386.subweibullRadius`:
  the extended nonnegative radius of convergence of the exponential moment `E[exp(λ^q |X|^q)]`.
- `Papers.arxiv_2407_11386.isSubweibull_iff_cond_neg_and_nonneg`,
  `Papers.arxiv_2407_11386.subweibullRadius_eq_min_cond_neg_nonneg`:
  decomposition of the sub-Weibull property and radius of convergence into conditional negative
  and nonnegative parts.
- `Papers.arxiv_2407_11386.isSubweibull_iff_tail_bound`,
  `Papers.arxiv_2407_11386.isSubweibull_iff_moment_bound`,
  `Papers.arxiv_2407_11386.isSubweibull_iff_mgf_rpow_bound`,
  `Papers.arxiv_2407_11386.isSubweibull_tfae`:
  equivalent characterizations of sub-Weibull random variables via tail decay, growth of absolute
  moments, and local exponential moment bounds for `|X|^q`.

## Source correspondence

- `exp_tilt.tex` (`arXiv:2407.11386v1`), Section 3:
  - Definition 3.1: `IsSubweibull`, `IsStrictlySubweibull`,
    `IsBroadlySubweibull`.
  - Definition 3.2: `subweibullRadius`.
  - Lemma 2: `isSubweibull_iff_cond_neg_and_nonneg`,
    `subweibullRadius_eq_min_cond_neg_nonneg`.
  - Proposition 3.1: `isSubweibull_iff_tail_bound`,
    `isSubweibull_iff_moment_bound`, `isSubweibull_iff_mgf_rpow_bound`, `isSubweibull_tfae`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11386

variable {Ω : Type*} {m : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω}

/-! ### Sub-Weibull predicates -/

/-- A real random variable `X` is `q`-sub-Weibull with respect to `μ` if `q > 0` and
`exp (lam ^ q * |X| ^ q)` is `μ`-integrable for some `lam > 0`. -/
def IsSubweibull (q : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  0 < q ∧ ∃ lam : ℝ, 0 < lam ∧ Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ

/-- A real random variable `X` is strictly `q`-sub-Weibull with respect to `μ` if `q > 0` and
`exp (lam ^ q * |X| ^ q)` is `μ`-integrable for all `lam > 0`. -/
def IsStrictlySubweibull (q : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  0 < q ∧ ∀ lam : ℝ, 0 < lam → Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ

/-- A real random variable `X` is broadly `q`-sub-Weibull with respect to `μ` if it is
`q`-sub-Weibull but not strictly `q`-sub-Weibull. -/
def IsBroadlySubweibull (q : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  IsSubweibull q X μ ∧ ¬ IsStrictlySubweibull q X μ

/-- Unfolding lemma for `IsSubweibull`. -/
theorem isSubweibull_def {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubweibull q X μ ↔
      0 < q ∧ ∃ lam : ℝ, 0 < lam ∧ Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
  Iff.rfl

/-- Unfolding lemma for `IsStrictlySubweibull`. -/
theorem isStrictlySubweibull_def {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsStrictlySubweibull q X μ ↔
      0 < q ∧ ∀ lam : ℝ, 0 < lam → Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
  Iff.rfl

/-- Unfolding lemma for `IsBroadlySubweibull`. -/
theorem isBroadlySubweibull_def {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsBroadlySubweibull q X μ ↔ IsSubweibull q X μ ∧ ¬ IsStrictlySubweibull q X μ :=
  Iff.rfl

/-- A `q`-sub-Weibull random variable has positive exponent `q > 0`. -/
theorem IsSubweibull.pos {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} (h : IsSubweibull q X μ) : 0 < q :=
  h.1

/-- A strictly `q`-sub-Weibull random variable has positive exponent `q > 0`. -/
theorem IsStrictlySubweibull.pos {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStrictlySubweibull q X μ) : 0 < q :=
  h.1

/-- Every strictly `q`-sub-Weibull random variable is `q`-sub-Weibull. -/
theorem IsStrictlySubweibull.isSubweibull {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsStrictlySubweibull q X μ) : IsSubweibull q X μ :=
  ⟨h.1, 1, zero_lt_one, h.2 1 zero_lt_one⟩

/-- Monotonicity of `exp (lam ^ q * |X| ^ q)` integrability in `0 ≤ lam₁ ≤ lam₂` for `q > 0`. -/
theorem integrable_exp_rpow_of_le {q lam₁ lam₂ : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hq : 0 < q) (h1 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂)
    (hInt : Integrable (fun ω ↦ Real.exp (lam₂ ^ q * |X ω| ^ q)) μ) :
    Integrable (fun ω ↦ Real.exp (lam₁ ^ q * |X ω| ^ q)) μ := by
  have h2 : 0 ≤ lam₂ := h1.trans h12
  have h_le : ∀ ω, ‖Real.exp (lam₁ ^ q * |X ω| ^ q)‖ ≤ ‖Real.exp (lam₂ ^ q * |X ω| ^ q)‖ := by
    intro ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1 h12 hq.le)
        (Real.rpow_nonneg (abs_nonneg _) q)
  rcases eq_or_lt_of_le h1 with rfl | h1_pos
  · have h_eq : (fun ω ↦ Real.exp ((0 : ℝ) ^ q * |X ω| ^ q)) = fun _ ↦ 1 := by
      ext ω
      simp [Real.zero_rpow hq.ne']
    rw [h_eq]
    exact hInt.mono' aestronglyMeasurable_const <| ae_of_all _ fun ω ↦ by
      simpa [Real.zero_rpow hq.ne'] using h_le ω
  · have hlam2_ne : lam₂ ^ q ≠ 0 := (Real.rpow_pos_of_pos (h1_pos.trans_le h12) q).ne'
    have hm1 : AEMeasurable (fun ω ↦ lam₂ ^ q * |X ω| ^ q) μ := by
      simpa only [Function.comp_def, Real.log_exp] using
        Real.measurable_log.comp_aemeasurable hInt.aemeasurable
    have hm2 : AEMeasurable (fun ω ↦ |X ω| ^ q) μ := by
      simpa [inv_mul_cancel_left₀ hlam2_ne] using hm1.const_mul (lam₂ ^ q)⁻¹
    have hasm : AEStronglyMeasurable (fun ω ↦ Real.exp (lam₁ ^ q * |X ω| ^ q)) μ :=
      (Real.continuous_exp.measurable.comp_aemeasurable
        (hm2.const_mul (lam₁ ^ q))).aestronglyMeasurable
    exact hInt.mono hasm (ae_of_all _ h_le)

/-- Negating a random variable preserves the `q`-sub-Weibull property. -/
@[simp]
theorem isSubweibull_neg {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubweibull q (fun ω ↦ -X ω) μ ↔ IsSubweibull q X μ := by
  simp only [IsSubweibull, abs_neg]

/-- Negating a random variable preserves the strictly `q`-sub-Weibull property. -/
@[simp]
theorem isStrictlySubweibull_neg {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsStrictlySubweibull q (fun ω ↦ -X ω) μ ↔ IsStrictlySubweibull q X μ := by
  simp only [IsStrictlySubweibull, abs_neg]

/-- Taking the absolute value of a random variable preserves the `q`-sub-Weibull property. -/
@[simp]
theorem isSubweibull_abs {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubweibull q (fun ω ↦ |X ω|) μ ↔ IsSubweibull q X μ := by
  simp only [IsSubweibull, abs_abs]

/-- Taking the absolute value preserves the strictly `q`-sub-Weibull property. -/
@[simp]
theorem isStrictlySubweibull_abs {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsStrictlySubweibull q (fun ω ↦ |X ω|) μ ↔ IsStrictlySubweibull q X μ := by
  simp only [IsStrictlySubweibull, abs_abs]

private lemma measurable_exp_mul_abs_rpow (lam q : ℝ) :
    Measurable (fun x : ℝ ↦ Real.exp (lam ^ q * |x| ^ q)) :=
  Real.continuous_exp.measurable.comp
    ((continuous_abs.measurable.pow_const q).const_mul (lam ^ q))

/-- If `X` is `q`-sub-Weibull under `μ`, then `|X|` is `μ`-a.e. measurable. -/
theorem aemeasurable_abs_of_isSubweibull {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsSubweibull q X μ) : AEMeasurable (fun ω ↦ |X ω|) μ := by
  obtain ⟨hq, lam, hlam, hInt⟩ := h
  have hlamq : lam ^ q ≠ 0 := (Real.rpow_pos_of_pos hlam q).ne'
  have hm1 : AEMeasurable (fun ω ↦ lam ^ q * |X ω| ^ q) μ := by
    simpa only [Function.comp_def, Real.log_exp] using
      Real.measurable_log.comp_aemeasurable hInt.aemeasurable
  have hm2 : AEMeasurable (fun ω ↦ |X ω| ^ q) μ := by
    simpa [inv_mul_cancel_left₀ hlamq] using hm1.const_mul (lam ^ q)⁻¹
  have hm3 : AEMeasurable (fun ω ↦ (|X ω| ^ q) ^ (1 / q)) μ :=
    hm2.pow_const (1 / q)
  refine hm3.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- For `q > 0`, `X` is `q`-sub-Weibull if and only if `|X| ^ q` is `1`-sub-Weibull
(sub-exponential). -/
theorem isSubweibull_iff_isSubweibull_one_abs_rpow {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hq : 0 < q) :
    IsSubweibull q X μ ↔ IsSubweibull 1 (fun ω ↦ |X ω| ^ q) μ := by
  constructor
  · rintro ⟨_, lam, hlam, hInt⟩
    refine ⟨zero_lt_one, lam ^ q, Real.rpow_pos_of_pos hlam q, ?_⟩
    simpa only [Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] using hInt
  · rintro ⟨_, r, hr, hInt⟩
    refine ⟨hq, r ^ (1 / q), Real.rpow_pos_of_pos hr (1 / q), ?_⟩
    have hrpow : (r ^ (1 / q)) ^ q = r := by
      rw [← Real.rpow_mul hr.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    simpa only [hrpow, Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] using hInt

/-- For `q > 0`, `X` is strictly `q`-sub-Weibull if and only if `|X| ^ q` is strictly
`1`-sub-Weibull (strictly sub-exponential). -/
theorem isStrictlySubweibull_iff_isStrictlySubweibull_one_abs_rpow {q : ℝ} {X : Ω → ℝ}
    {μ : Measure Ω} (hq : 0 < q) :
    IsStrictlySubweibull q X μ ↔ IsStrictlySubweibull 1 (fun ω ↦ |X ω| ^ q) μ := by
  constructor
  · rintro ⟨_, hAll⟩
    refine ⟨zero_lt_one, fun r hr ↦ ?_⟩
    have hrpow : (r ^ (1 / q)) ^ q = r := by
      rw [← Real.rpow_mul hr.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    simpa only [Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), hrpow] using
      hAll (r ^ (1 / q)) (Real.rpow_pos_of_pos hr (1 / q))
  · rintro ⟨_, hAll⟩
    refine ⟨hq, fun lam hlam ↦ ?_⟩
    simpa only [Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] using
      hAll (lam ^ q) (Real.rpow_pos_of_pos hlam q)

/-- Identically distributed random variables have the same `q`-sub-Weibull property. -/
theorem isSubweibull_congr_identDistrib {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {Y : Ω' → ℝ} {ν : Measure Ω'} {q : ℝ} (h : IdentDistrib X Y μ ν) :
    IsSubweibull q X μ ↔ IsSubweibull q Y ν := by
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  exact (h.comp (measurable_exp_mul_abs_rpow lam q)).integrable_iff

/-- Identically distributed random variables have the same strictly `q`-sub-Weibull property. -/
theorem isStrictlySubweibull_congr_identDistrib {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {Y : Ω' → ℝ} {ν : Measure Ω'} {q : ℝ} (h : IdentDistrib X Y μ ν) :
    IsStrictlySubweibull q X μ ↔ IsStrictlySubweibull q Y ν := by
  refine and_congr_right fun _ ↦ forall_congr' fun lam ↦ imp_congr_right fun _ ↦ ?_
  exact (h.comp (measurable_exp_mul_abs_rpow lam q)).integrable_iff

/-- A random variable on a probability space is `1`-sub-Weibull (sub-exponential) if and only if
its moment generating function is finite on an open neighborhood `(-δ, δ)` of zero. -/
theorem isSubweibull_one_iff_exists_mgf_nhds [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) :
    IsSubweibull 1 X μ ↔
      ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  constructor
  · rintro ⟨_, lam, hlam, hInt⟩
    have hInt' : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) μ := by
      simpa only [Real.rpow_one] using hInt
    refine ⟨lam, hlam, fun t ht ↦ ?_⟩
    have h_abs : |t| ≤ lam := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have h_exp_abs : Integrable (fun ω ↦ Real.exp (|t| * |X ω|)) μ :=
      integrable_exp_mul_of_nonneg_of_le hInt' (abs_nonneg t) h_abs
    refine h_exp_abs.mono (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self (t * X ω)).trans_eq (abs_mul t (X ω)))
  · rintro ⟨δ, hδ, hmgf⟩
    refine ⟨zero_lt_one, δ / 2, half_pos hδ, ?_⟩
    have hpos : Integrable (fun ω ↦ Real.exp ((δ / 2) * X ω)) μ :=
      hmgf (δ / 2) ⟨by linarith, by linarith⟩
    have hneg : Integrable (fun ω ↦ Real.exp (-(δ / 2) * X ω)) μ :=
      hmgf (-(δ / 2)) ⟨by linarith, by linarith⟩
    simpa only [Real.rpow_one] using integrable_exp_mul_abs hpos hneg

/-! ### Radius of convergence -/

/-- The radius of convergence of the `q`-sub-Weibull exponential moment of `X` under `μ`. -/
noncomputable def subweibullRadius (q : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  if 0 < q then
    ⨆ (lam : ℝ≥0) (_ : 0 < lam)
      (_ : Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ), (lam : ℝ≥0∞)
  else 0

/-- Unfolding lemma for `subweibullRadius`. -/
theorem subweibullRadius_def {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    subweibullRadius q X μ =
      if 0 < q then
        ⨆ (lam : ℝ≥0) (_ : 0 < lam)
          (_ : Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ), (lam : ℝ≥0∞)
      else 0 :=
  rfl

/-- If `X` is not `q`-sub-Weibull, then its `q`-sub-Weibull radius of convergence is `0`. -/
theorem subweibullRadius_eq_zero_of_not_isSubweibull {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (h : ¬ IsSubweibull q X μ) : subweibullRadius q X μ = 0 := by
  rw [subweibullRadius]
  split_ifs with hq
  · refine le_antisymm ?_ bot_le
    exact iSup_le fun lam ↦ iSup_le fun hlam ↦ iSup_le fun hInt ↦
      False.elim (h ⟨hq, lam, hlam, hInt⟩)
  · rfl

/-- `X` is `q`-sub-Weibull if and only if its `q`-sub-Weibull radius of convergence is positive. -/
theorem isSubweibull_iff_subweibullRadius_pos {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubweibull q X μ ↔ 0 < subweibullRadius q X μ := by
  constructor
  · rintro ⟨hq, lam, hlam, hInt⟩
    let lam' : ℝ≥0 := ⟨lam, hlam.le⟩
    rw [subweibullRadius]
    split_ifs
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hlam)
      (le_iSup_of_le lam' (le_iSup_of_le hlam (le_iSup_of_le hInt le_rfl)))
  · intro h
    rw [subweibullRadius] at h
    split_ifs at h with hq
    · obtain ⟨lam, hlt⟩ := lt_iSup_iff.mp h
      obtain ⟨hlam, hlt⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hInt, _⟩ := lt_iSup_iff.mp hlt
      exact ⟨hq, lam, hlam, hInt⟩
    · exact False.elim (lt_irrefl 0 h)

/-- Every `lam ≥ 0` strictly below `subweibullRadius q X μ` yields an integrable exponential
moment `exp (lam ^ q * |X| ^ q)`. -/
theorem integrable_exp_rpow_of_lt_subweibullRadius {q : ℝ} {lam : ℝ≥0} {X : Ω → ℝ}
    {μ : Measure Ω} (hlam : (lam : ℝ≥0∞) < subweibullRadius q X μ) :
    Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ := by
  have hpos : 0 < subweibullRadius q X μ := bot_le.trans_lt hlam
  rw [subweibullRadius] at hlam hpos
  split_ifs at hlam hpos with hq
  · obtain ⟨r, hr⟩ := lt_iSup_iff.mp hlam
    obtain ⟨_, hr⟩ := lt_iSup_iff.mp hr
    obtain ⟨hrInt, hlt⟩ := lt_iSup_iff.mp hr
    exact integrable_exp_rpow_of_le hq lam.coe_nonneg
      (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hlt).le) hrInt
  · exact False.elim (lt_irrefl 0 hpos)

/-- Every `lam ≥ 0` strictly above `subweibullRadius q X μ` (with `q > 0`) fails to yield an
integrable exponential moment `exp (lam ^ q * |X| ^ q)`. -/
theorem not_integrable_exp_rpow_of_subweibullRadius_lt {q : ℝ} {lam : ℝ≥0} {X : Ω → ℝ}
    {μ : Measure Ω} (hq : 0 < q) (hlam : subweibullRadius q X μ < (lam : ℝ≥0∞)) :
    ¬ Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ := by
  intro hInt
  have hlam_pos : 0 < lam := ENNReal.coe_pos.mp (bot_le.trans_lt hlam)
  have hle : (lam : ℝ≥0∞) ≤ subweibullRadius q X μ := by
    rw [subweibullRadius]
    split_ifs
    exact le_iSup_of_le lam (le_iSup_of_le hlam_pos (le_iSup_of_le hInt le_rfl))
  exact hle.not_gt hlam

/-- `X` is strictly `q`-sub-Weibull if and only if its `q`-sub-Weibull radius of convergence is
`⊤`. -/
theorem isStrictlySubweibull_iff_subweibullRadius_eq_top {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsStrictlySubweibull q X μ ↔ subweibullRadius q X μ = ⊤ := by
  constructor
  · rintro ⟨hq, hAll⟩
    rw [subweibullRadius]
    split_ifs
    rw [iSup_eq_top]
    intro b hb
    let lam : ℝ≥0 := b.toNNReal + 1
    have hlam : 0 < lam := zero_lt_one.trans_le le_add_self
    have hlt : b < (lam : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hb.ne, ENNReal.coe_lt_coe]
      exact lt_add_one _
    exact ⟨lam, lt_of_lt_of_le hlt
      (le_iSup_of_le hlam (le_iSup_of_le (hAll lam hlam) le_rfl))⟩
  · intro h
    have hq : 0 < q := by
      by_contra hnq
      simp [subweibullRadius, hnq] at h
    refine ⟨hq, fun lam hlam ↦ ?_⟩
    exact integrable_exp_rpow_of_lt_subweibullRadius (lam := ⟨lam, hlam.le⟩)
      (h ▸ ENNReal.coe_lt_top)

/-- `X` is broadly `q`-sub-Weibull if and only if its `q`-sub-Weibull radius of convergence lies
strictly between `0` and `⊤`. -/
theorem isBroadlySubweibull_iff {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    IsBroadlySubweibull q X μ ↔ 0 < subweibullRadius q X μ ∧ subweibullRadius q X μ < ⊤ := by
  rw [isBroadlySubweibull_def, isSubweibull_iff_subweibullRadius_pos,
    isStrictlySubweibull_iff_subweibullRadius_eq_top, lt_top_iff_ne_top]

/-- Characterization of `subweibullRadius q X μ = R` for `q > 0` by integrability below `R` and
non-integrability above `R`. -/
theorem subweibullRadius_eq_iff {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ≥0∞} (hq : 0 < q) :
    subweibullRadius q X μ = R ↔
      (∀ lam : ℝ≥0, (lam : ℝ≥0∞) < R →
        Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ) ∧
      (∀ lam : ℝ≥0, R < (lam : ℝ≥0∞) →
        ¬ Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ) := by
  constructor
  · rintro rfl
    exact ⟨fun _ h ↦ integrable_exp_rpow_of_lt_subweibullRadius h,
      fun _ h ↦ not_integrable_exp_rpow_of_subweibullRadius_lt hq h⟩
  · rintro ⟨h_lt, h_gt⟩
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨lam, hR, hsub⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
      exact h_gt lam hR (integrable_exp_rpow_of_lt_subweibullRadius hsub)
    · refine ENNReal.le_of_forall_nnreal_lt fun lam hlam ↦ ?_
      by_contra! hlt
      exact not_integrable_exp_rpow_of_subweibullRadius_lt hq hlt (h_lt lam hlam)

/-- Negating a random variable preserves its `q`-sub-Weibull radius of convergence. -/
@[simp]
theorem subweibullRadius_neg {q : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    subweibullRadius q (fun ω ↦ -X ω) μ = subweibullRadius q X μ := by
  simp only [subweibullRadius, abs_neg]

/-- Identically distributed random variables have the same `q`-sub-Weibull radius of
convergence. -/
theorem subweibullRadius_congr_identDistrib {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {Y : Ω' → ℝ} {ν : Measure Ω'} {q : ℝ} (h : IdentDistrib X Y μ ν) :
    subweibullRadius q X μ = subweibullRadius q Y ν := by
  simp only [subweibullRadius]
  split_ifs
  · congr 1 with lam
    congr 1 with _
    have hiff : Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ ↔
        Integrable (fun ω' ↦ Real.exp ((lam : ℝ) ^ q * |Y ω'| ^ q)) ν :=
      (h.comp (measurable_exp_mul_abs_rpow lam q)).integrable_iff
    simp only [hiff]
  · rfl

/-! ### Conditional decomposition into negative and nonnegative parts -/

private lemma integrable_iff_cond_neg_and_nonneg [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hp0 : μ.real {ω | X ω < 0} ≠ 0) (hp1 : μ.real {ω | X ω < 0} ≠ 1)
    (f : Ω → ℝ) :
    Integrable f μ ↔
      Integrable f (μ[|{ω | X ω < 0}]) ∧ Integrable f (μ[|{ω | 0 ≤ X ω}]) := by
  let s : Set Ω := {ω | X ω < 0}
  let t : Set Ω := {ω | 0 ≤ X ω}
  have hst_union : s ∪ t = Set.univ := by
    ext ω
    simp [s, t, lt_or_ge]
  have hs_meas : NullMeasurableSet s μ := hX.nullMeasurable measurableSet_Iio
  have hadd : μ.real s + μ.real t = 1 := by
    have hc := measureReal_add_measureReal_compl₀ (μ := μ) hs_meas
    have hcompl : sᶜ = t := by
      ext ω
      simp [s, t]
    simpa [hcompl] using hc
  have hs_ne : μ s ≠ 0 := by
    intro h0
    apply hp0
    simp [s, measureReal_def, h0]
  have ht_ne : μ t ≠ 0 := by
    intro h0
    have ht0 : μ.real t = 0 := by simp [measureReal_def, h0]
    apply hp1
    linarith
  have hs_cond : Integrable f (μ[|s]) ↔ IntegrableOn f s μ :=
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s))
      (ENNReal.inv_ne_top.mpr hs_ne)
  have ht_cond : Integrable f (μ[|t]) ↔ IntegrableOn f t μ :=
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top μ t))
      (ENNReal.inv_ne_top.mpr ht_ne)
  rw [hs_cond, ht_cond, ← integrableOn_union, hst_union, integrableOn_univ]

/-- A random variable `X` with `0 < P(X < 0) < 1` is `q`-sub-Weibull if and only if both
`[-X | X < 0]` and `[X | 0 ≤ X]` are `q`-sub-Weibull. -/
theorem isSubweibull_iff_cond_neg_and_nonneg [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q)
    (hp0 : μ.real {ω | X ω < 0} ≠ 0) (hp1 : μ.real {ω | X ω < 0} ≠ 1) :
    IsSubweibull q X μ ↔
      IsSubweibull q (fun ω ↦ -X ω) (μ[|{ω | X ω < 0}]) ∧
        IsSubweibull q X (μ[|{ω | 0 ≤ X ω}]) := by
  have hsplit : ∀ lam : ℝ,
      Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ ↔
        Integrable (fun ω ↦ Real.exp (lam ^ q * |-X ω| ^ q)) (μ[|{ω | X ω < 0}]) ∧
          Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) (μ[|{ω | 0 ≤ X ω}]) := by
    intro lam
    simpa only [abs_neg] using
      integrable_iff_cond_neg_and_nonneg hX hp0 hp1 (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q))
  constructor
  · rintro ⟨_, lam, hlam, hInt⟩
    obtain ⟨h1, h2⟩ := (hsplit lam).mp hInt
    exact ⟨⟨hq, lam, hlam, h1⟩, ⟨hq, lam, hlam, h2⟩⟩
  · rintro ⟨⟨_, lam₁, hlam₁, h1⟩, ⟨_, lam₂, hlam₂, h2⟩⟩
    let lam : ℝ := min lam₁ lam₂
    have hlam : 0 < lam := lt_min hlam₁ hlam₂
    have h1' := integrable_exp_rpow_of_le hq hlam.le (min_le_left lam₁ lam₂) h1
    have h2' := integrable_exp_rpow_of_le hq hlam.le (min_le_right lam₁ lam₂) h2
    exact ⟨hq, lam, hlam, (hsplit lam).mpr ⟨h1', h2'⟩⟩

/-- If `0 < P(X < 0) < 1`, the `q`-sub-Weibull radius of convergence of `X` is the minimum of the
radii of convergence of `[-X | X < 0]` and `[X | 0 ≤ X]`. -/
theorem subweibullRadius_eq_min_cond_neg_nonneg [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q)
    (hp0 : μ.real {ω | X ω < 0} ≠ 0) (hp1 : μ.real {ω | X ω < 0} ≠ 1) :
    subweibullRadius q X μ =
      min (subweibullRadius q (fun ω ↦ -X ω) (μ[|{ω | X ω < 0}]))
        (subweibullRadius q X (μ[|{ω | 0 ≤ X ω}])) := by
  let R₁ := subweibullRadius q (fun ω ↦ -X ω) (μ[|{ω | X ω < 0}])
  let R₂ := subweibullRadius q X (μ[|{ω | 0 ≤ X ω}])
  rw [subweibullRadius_eq_iff hq]
  have hsplit : ∀ lam : ℝ≥0,
      Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) μ ↔
        Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |-X ω| ^ q)) (μ[|{ω | X ω < 0}]) ∧
          Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) (μ[|{ω | 0 ≤ X ω}]) := by
    intro lam
    simpa only [abs_neg] using
      integrable_iff_cond_neg_and_nonneg hX hp0 hp1
        (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q))
  constructor
  · intro lam hlam
    rw [lt_min_iff] at hlam
    exact (hsplit lam).mpr ⟨integrable_exp_rpow_of_lt_subweibullRadius hlam.1,
      integrable_exp_rpow_of_lt_subweibullRadius hlam.2⟩
  · intro lam hlam
    rw [min_lt_iff] at hlam
    rw [hsplit lam, not_and_or]
    rcases hlam with h1 | h2
    · exact Or.inl (not_integrable_exp_rpow_of_subweibullRadius_lt hq h1)
    · exact Or.inr (not_integrable_exp_rpow_of_subweibullRadius_lt hq h2)

/-! ### Equivalent characterizations of sub-Weibull random variables -/

private lemma one_le_integral_exp_rpow [IsProbabilityMeasure μ] {lam q : ℝ}
    (hlam : 0 ≤ lam) (hInt : Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ) :
    1 ≤ ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ := by
  have h1 : (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ := by simp
  rw [h1]
  exact integral_mono (integrable_const 1) hInt fun ω ↦
    Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hlam q) (Real.rpow_nonneg (abs_nonneg _) q))

private lemma isSubweibull_to_tail_bound [IsProbabilityMeasure μ] {q : ℝ}
    (h : IsSubweibull q X μ) :
    ∃ K > 0, ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-((t / K) ^ q)) := by
  obtain ⟨hq, lam, hlam, hInt⟩ := h
  let M : ℝ := ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ
  have hM1 : 1 ≤ M := one_le_integral_exp_rpow hlam.le hInt
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hmarkov : ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ M * Real.exp (-(lam ^ q * t ^ q)) := by
    intro t ht
    have hsub : {ω | t < |X ω|} ⊆
        {ω | Real.exp (lam ^ q * t ^ q) ≤ Real.exp (lam ^ q * |X ω| ^ q)} := by
      intro ω (hω : t < |X ω|)
      exact Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht hω.le hq.le) (Real.rpow_nonneg hlam.le q)
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hInt (Real.exp (lam ^ q * t ^ q))
    have hm' :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (Real.exp_pos _).le).trans hm
    exact ((le_div_iff₀' (Real.exp_pos _)).mpr hm').trans_eq (by rw [div_eq_mul_inv, Real.exp_neg])
  rcases le_or_gt M 2 with hM2 | hM2
  · refine ⟨1 / lam, one_div_pos.mpr hlam, fun t ht ↦ ?_⟩
    have hdiv : (t / (1 / lam)) ^ q = lam ^ q * t ^ q := by
      rw [one_div, div_inv_eq_mul, mul_comm, Real.mul_rpow hlam.le ht]
    rw [hdiv]
    exact (hmarkov t ht).trans (mul_le_mul_of_nonneg_right hM2 (Real.exp_pos _).le)
  · let c : ℝ := Real.log M / Real.log 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hc1 : 1 < c := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hM2)
    have hc0 : 0 < c := zero_lt_one.trans hc1
    let K : ℝ := (1 / lam) * c ^ (1 / q)
    have hK0 : 0 < K := mul_pos (one_div_pos.mpr hlam) (Real.rpow_pos_of_pos hc0 (1 / q))
    refine ⟨K, hK0, fun t ht ↦ ?_⟩
    have hdiv : (t / K) ^ q = (lam ^ q * t ^ q) / c := by
      have h1 : t / K = (lam * t) / c ^ (1 / q) := by
        dsimp [K]
        field_simp
      rw [h1, Real.div_rpow (mul_nonneg hlam.le ht) (Real.rpow_nonneg hc0.le _) q,
        Real.mul_rpow hlam.le ht, ← Real.rpow_mul hc0.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    rw [hdiv]
    rcases le_or_gt (lam ^ q * t ^ q) (Real.log M) with htM | htM
    · have hexp_le : (lam ^ q * t ^ q) / c ≤ Real.log 2 := by
        have h1 : (lam ^ q * t ^ q) / c ≤ Real.log M / c := div_le_div_of_nonneg_right htM hc0.le
        have h2 : Real.log M / c = Real.log 2 := by
          dsimp [c]
          field_simp [hlogM_pos.ne']
        exact h1.trans_eq h2
      have htwo : (1 : ℝ) ≤ 2 * Real.exp (-((lam ^ q * t ^ q) / c)) := by
        have h2eq : (1 : ℝ) = 2 * Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
        rw [h2eq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_le)) (by norm_num)
      exact measureReal_le_one.trans htwo
    · have hM_eq : M * Real.exp (-(lam ^ q * t ^ q)) =
          Real.exp (Real.log M - lam ^ q * t ^ q) := by
        rw [← Real.exp_log hM0, ← Real.exp_add, Real.exp_log hM0, sub_eq_add_neg]
      have h2_eq : 2 * Real.exp (-((lam ^ q * t ^ q) / c)) =
          Real.exp (Real.log 2 - (lam ^ q * t ^ q) / c) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_log (by norm_num),
          sub_eq_add_neg]
      refine (hmarkov t ht).trans ?_
      rw [hM_eq, h2_eq, Real.exp_le_exp]
      have hdiff : (Real.log 2 - (lam ^ q * t ^ q) / c) - (Real.log M - lam ^ q * t ^ q) =
          (1 - 1 / c) * (lam ^ q * t ^ q - Real.log M) := by
        have hlogM : Real.log M = c * Real.log 2 := by
          dsimp [c]
          field_simp
        rw [hlogM]
        field_simp
        ring
      have hpos : 0 ≤ (1 - 1 / c) * (lam ^ q * t ^ q - Real.log M) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one hc0).mpr hc1.le)) (sub_nonneg.mpr htM.le)
      linarith

private lemma tail_bound_to_mgf_rpow_bound [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q)
    (h : ∃ K > 0, ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-((t / K) ^ q))) :
    ∃ K > 0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 / K →
      Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ ∧
        ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ ≤ Real.exp (K ^ q * lam ^ q) := by
  obtain ⟨K₁, hK₁, hTail⟩ := h
  let K₃ : ℝ := (4 * K₁ ^ q) ^ (1 / q)
  have hK₃_pos : 0 < K₃ := Real.rpow_pos_of_pos (by positivity) (1 / q)
  have hK₃_pow : K₃ ^ q = 4 * K₁ ^ q := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  refine ⟨K₃, hK₃_pos, fun lam hlam0 hlamK ↦ ?_⟩
  let s : ℝ := lam ^ q
  have hs0 : 0 < s := Real.rpow_pos_of_pos hlam0 q
  have hs_le : s ≤ 1 / (4 * K₁ ^ q) := by
    have h1 : lam ^ q ≤ (1 / K₃) ^ q := Real.rpow_le_rpow hlam0.le hlamK hq.le
    rwa [Real.div_rpow zero_le_one hK₃_pos.le q, Real.one_rpow, hK₃_pow] at h1
  let δ : ℝ := 1 / K₁ ^ q - s
  have hK₁q : 0 < K₁ ^ q := Real.rpow_pos_of_pos hK₁ q
  have hδ_ge : 1 / (2 * K₁ ^ q) ≤ δ := by
    have h_quarter : (1 : ℝ) / (4 * K₁ ^ q) ≤ 1 / (2 * K₁ ^ q) := by
      gcongr
      norm_num
    dsimp [δ]
    calc 1 / (2 * K₁ ^ q)
      _ = 1 / K₁ ^ q - 1 / (2 * K₁ ^ q) := by ring
      _ ≤ 1 / K₁ ^ q - 1 / (4 * K₁ ^ q) := sub_le_sub_left h_quarter _
      _ ≤ 1 / K₁ ^ q - s := sub_le_sub_left hs_le _
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  let f : Ω → ℝ := fun ω ↦ |X ω| ^ q
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hf_mble : AEMeasurable f μ :=
    (continuous_abs.measurable.pow_const q).comp_aemeasurable hX
  let g : ℝ → ℝ := fun t ↦ s * Real.exp (s * t)
  have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hg_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ g t :=
    ae_of_all _ fun t ↦ by positivity
  have h_layer := lintegral_comp_eq_lintegral_meas_lt_mul μ hf_nn hf_mble hg_int hg_nn
  have h_antideriv : ∀ ω, ∫ t in (0 : ℝ)..f ω, g t = Real.exp (s * f ω) - 1 := by
    intro ω
    have hd : ∀ x ∈ uIcc (0 : ℝ) (f ω),
        HasDerivAt (fun t ↦ Real.exp (s * t)) (g x) x := by
      intro x _
      simpa [g, mul_comm] using ((hasDerivAt_id x).const_mul s).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (f ω))]
    simp
  simp_rw [h_antideriv] at h_layer
  have h_integrand_le : ∀ t ∈ Ioi (0 : ℝ),
      μ {ω | t < f ω} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal ((2 * s) * Real.exp (-δ * t)) := by
    intro t (ht : 0 < t)
    let u : ℝ := t ^ (1 / q)
    have hu0 : 0 ≤ u := Real.rpow_nonneg ht.le _
    have huq : u ^ q = t := by
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hset : {ω | t < f ω} = {ω | u < |X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, f]
      nth_rw 1 [← huq]
      exact Real.rpow_lt_rpow_iff hu0 (abs_nonneg _) hq
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
      ← ENNReal.ofReal_mul measureReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have htail_u := (hTail u hu0).trans_eq <| by
      rw [Real.div_rpow hu0 hK₁.le q, huq]
    have hprod : (2 * Real.exp (-(t / K₁ ^ q))) * g t = (2 * s) * Real.exp (-δ * t) := by
      calc (2 * Real.exp (-(t / K₁ ^ q))) * g t
        _ = 2 * s * (Real.exp (-(t / K₁ ^ q)) * Real.exp (s * t)) := by
          dsimp [g]
          ring
        _ = 2 * s * Real.exp (-(t / K₁ ^ q) + s * t) := by rw [← Real.exp_add]
        _ = (2 * s) * Real.exp (-δ * t) := by
          dsimp [δ]
          congr 2
          ring
    exact (mul_le_mul_of_nonneg_right htail_u (by positivity)).trans_eq hprod
  have h_exp_int : IntegrableOn (fun t : ℝ ↦ (2 * s) * Real.exp (-δ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ0) 0).const_mul (2 * s)
  have h_lint_sub : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * f ω) - 1) ∂μ ≤
      ENNReal.ofReal (2 * s / δ) := by
    rw [h_layer]
    have hmono := setLIntegral_mono' (μ := volume) measurableSet_Ioi h_integrand_le
    have hint_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * s) * Real.exp (-δ * t)) =
        ENNReal.ofReal (2 * s / δ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal h_exp_int (ae_of_all _ fun _ ↦ by positivity)]
      congr 1
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hδ0) 0]
      simp [div_eq_mul_inv]
    exact hmono.trans_eq hint_eq
  have h_lint_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * f ω)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * s / δ) := by
    have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (s * f ω)) =
        ENNReal.ofReal (Real.exp (s * f ω) - 1) + 1 := by
      intro ω
      have h1 : (1 : ℝ) ≤ Real.exp (s * f ω) :=
        Real.one_le_exp (mul_nonneg hs0.le (Real.rpow_nonneg (abs_nonneg _) q))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) zero_le_one,
        sub_add_cancel]
    simp_rw [hsplit]
    rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ,
      ← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one (by positivity),
      add_comm _ (ENNReal.ofReal 1)]
    exact add_le_add_right h_lint_sub (ENNReal.ofReal 1)
  have hasm : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
    (measurable_exp_mul_abs_rpow lam q).comp_aemeasurable hX |>.aestronglyMeasurable
  have hInt : Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ := by
    refine ⟨hasm, ?_⟩
    have hfin : ∫⁻ ω, ‖Real.exp (lam ^ q * |X ω| ^ q)‖ₑ ∂μ < ⊤ := by
      have heq : (fun ω ↦ ‖Real.exp (lam ^ q * |X ω| ^ q)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (Real.exp (s * f ω)) := by
        ext ω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      rw [heq]
      exact h_lint_exp.trans_lt ENNReal.ofReal_lt_top
    exact hfin
  refine ⟨hInt, ?_⟩
  have h_bochner : ENNReal.ofReal (∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ) ≤
      ENNReal.ofReal (1 + 2 * s / δ) := by
    rwa [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have h_le1 : ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ ≤ 1 + 2 * s / δ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_bochner
  have h_le2 : 2 * s / δ ≤ K₃ ^ q * lam ^ q := by
    have h1 : 2 * s / δ ≤ 2 * s / (1 / (2 * K₁ ^ q)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hδ_ge
    have h2 : 2 * s / (1 / (2 * K₁ ^ q)) = K₃ ^ q * lam ^ q := by
      dsimp [s]
      rw [hK₃_pow, one_div, div_inv_eq_mul]
      ring
    exact h1.trans_eq h2
  exact h_le1.trans ((add_le_add_right h_le2 1).trans
    (by simpa [add_comm] using Real.add_one_le_exp (K₃ ^ q * lam ^ q)))

private lemma mgf_rpow_bound_to_isSubweibull {q : ℝ} (hq : 0 < q)
    (h : ∃ K > 0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 / K →
      Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ ∧
        ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ ≤ Real.exp (K ^ q * lam ^ q)) :
    IsSubweibull q X μ := by
  obtain ⟨K, hK, hmgf⟩ := h
  exact ⟨hq, 1 / K, one_div_pos.mpr hK, (hmgf (1 / K) (one_div_pos.mpr hK) le_rfl).1⟩

private lemma isSubweibull_to_moment_bound [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (h : IsSubweibull q X μ) :
    ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
      Integrable (fun ω ↦ |X ω| ^ p) μ ∧
        (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / q) := by
  obtain ⟨hq, lam, hlam, hInt⟩ := h
  let M : ℝ := ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ
  have hM1 : 1 ≤ M := one_le_integral_exp_rpow hlam.le hInt
  have hlamq : 0 < lam ^ q := Real.rpow_pos_of_pos hlam q
  let K : ℝ := M * (1 / (q * lam ^ q)) ^ (1 / q)
  have hK0 : 0 < K := mul_pos (zero_lt_one.trans_le hM1) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨K, hK0, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let C : ℝ := ((p / q) / lam ^ q) ^ (p / q)
  have hC0 : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hpt : ∀ ω, |X ω| ^ p ≤ C * Real.exp (lam ^ q * |X ω| ^ q) := by
    intro ω
    have hr := rpow_abs_le_mul_exp_abs (|X ω| ^ q) (p := p / q) (t := lam ^ q)
      (by positivity) hlamq.ne'
    have hx_nn : 0 ≤ |X ω| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    rw [abs_of_nonneg hx_nn, abs_of_pos hlamq, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ p hq.ne'] at hr
    exact hr
  have hasm : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) μ :=
    (continuous_abs.measurable.pow_const p).comp_aemeasurable hX |>.aestronglyMeasurable
  have hInt_p : Integrable (fun ω ↦ |X ω| ^ p) μ := by
    refine (hInt.const_mul C).mono hasm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      Real.norm_of_nonneg (mul_nonneg hC0 (Real.exp_pos _).le)]
    exact hpt ω
  refine ⟨hInt_p, ?_⟩
  have hint_le : ∫ ω, |X ω| ^ p ∂μ ≤ C * M := by
    calc ∫ ω, |X ω| ^ p ∂μ
      _ ≤ ∫ ω, C * Real.exp (lam ^ q * |X ω| ^ q) ∂μ :=
        integral_mono hInt_p (hInt.const_mul C) hpt
      _ = C * M := integral_const_mul C _
  have hint_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrpow : (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ C ^ (1 / p) * M ^ (1 / p) := by
    calc (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
      _ ≤ (C * M) ^ (1 / p) := Real.rpow_le_rpow hint_nn hint_le (by positivity)
      _ = C ^ (1 / p) * M ^ (1 / p) :=
        Real.mul_rpow hC0 (zero_lt_one.trans_le hM1).le
  have hC_pow : C ^ (1 / p) = (1 / (q * lam ^ q)) ^ (1 / q) * p ^ (1 / q) := by
    dsimp [C]
    rw [← Real.rpow_mul (by positivity)]
    have hbase_eq : (p / q) / lam ^ q = (1 / (q * lam ^ q)) * p := by ring
    have hexp_eq : p / q * (1 / p) = 1 / q := by field_simp
    rw [hexp_eq, hbase_eq, Real.mul_rpow (by positivity) hp0.le]
  have hM_pow : M ^ (1 / p) ≤ M := by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (div_le_one_of_le₀ hp hp0.le)
  calc (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
    _ ≤ C ^ (1 / p) * M ^ (1 / p) := hrpow
    _ ≤ ((1 / (q * lam ^ q)) ^ (1 / q) * p ^ (1 / q)) * M := by
      rw [hC_pow]
      exact mul_le_mul_of_nonneg_left hM_pow (by positivity)
    _ = K * p ^ (1 / q) := by
      dsimp [K]
      ring

private lemma moment_bound_to_isSubweibull [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q)
    (h : ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
      Integrable (fun ω ↦ |X ω| ^ p) μ ∧
        (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / q)) :
    IsSubweibull q X μ := by
  obtain ⟨K, hK, hMom⟩ := h
  let B : ℝ := 2 * K ^ q * q * Real.exp 1
  have hB : 0 < B := by positivity
  let lam : ℝ := B ^ (-(1 / q))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hB (-(1 / q))
  have hlamq : lam ^ q = B⁻¹ := by
    dsimp [lam]
    rw [← Real.rpow_mul hB.le, neg_mul, one_div_mul_cancel hq.ne', Real.rpow_neg_one]
  refine ⟨hq, lam, hlam, ?_⟩
  have hInt_qn : ∀ n : ℕ, Integrable (fun ω ↦ |X ω| ^ (q * n)) μ := by
    intro n
    rcases le_or_gt 1 (q * n) with hqn | hqn
    · exact (hMom (q * n) hqn).1
    · have hasm : AEStronglyMeasurable (fun ω ↦ |X ω| ^ (q * n)) μ :=
        (continuous_abs.measurable.pow_const (q * n)).comp_aemeasurable
          hX |>.aestronglyMeasurable
      have hdom : Integrable (fun ω ↦ (1 : ℝ) + |X ω|) μ :=
        (integrable_const 1).add (by simpa using (hMom 1 le_rfl).1)
      refine hdom.mono hasm (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (by positivity)]
      rcases le_or_gt |X ω| 1 with hx1 | hx1
      · exact (Real.rpow_le_one (abs_nonneg _) hx1 (by positivity)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · have hle1 : |X ω| ^ (q * n) ≤ |X ω| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le hqn.le
        rw [Real.rpow_one] at hle1
        exact hle1.trans (le_add_of_nonneg_left zero_le_one)
  let g : ℕ → ℝ := fun n ↦
    if 1 ≤ q * n then (1 / 2 : ℝ) ^ n else
      ((lam ^ q) ^ n / (Nat.factorial n : ℝ)) * ∫ ω, |X ω| ^ (q * n) ∂μ
  have hg_sum : Summable g := by
    let N : ℕ := Nat.ceil (1 / q)
    rw [← summable_nat_add_iff N]
    have heq : (fun n : ℕ ↦ g (n + N)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N) := by
      ext n
      have hqn : 1 ≤ q * ((n + N : ℕ) : ℝ) := by
        have hN : 1 / q ≤ ((n + N : ℕ) : ℝ) :=
          (Nat.le_ceil (1 / q)).trans (Nat.cast_le.mpr (Nat.le_add_left N n))
        exact (div_le_iff₀' hq).mp hN
      simp only [g, hqn, ↓reduceIte]
    rw [heq, summable_nat_add_iff N]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hterm_le : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((lam ^ q * |X ω| ^ q) ^ n / (Nat.factorial n : ℝ)) ∂μ ≤
        ENNReal.ofReal (g n) := by
    intro n
    have hfun : (fun ω ↦ (lam ^ q * |X ω| ^ q) ^ n / (Nat.factorial n : ℝ)) =
        fun ω ↦ ((lam ^ q) ^ n / (Nat.factorial n : ℝ)) * |X ω| ^ (q * n) := by
      ext ω
      rw [mul_pow, ← Real.rpow_natCast (|X ω| ^ q) n, ← Real.rpow_mul (abs_nonneg _)]
      ring
    have hInt_term :
        Integrable (fun ω ↦ (lam ^ q * |X ω| ^ q) ^ n / (Nat.factorial n : ℝ)) μ := by
      rw [hfun]
      exact (hInt_qn n).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_term (ae_of_all _ fun _ ↦ by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hfun, integral_const_mul]
    dsimp [g]
    split_ifs with hqn
    · have hmom_n := (hMom (q * n) hqn).2
      have hint_nn : 0 ≤ ∫ ω, |X ω| ^ (q * n) ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hint_bound : ∫ ω, |X ω| ^ (q * n) ∂μ ≤ (K ^ q * q) ^ n * (n : ℝ) ^ n := by
        have h1 : ∫ ω, |X ω| ^ (q * n) ∂μ =
            ((∫ ω, |X ω| ^ (q * n) ∂μ) ^ (1 / (q * n))) ^ (q * n) := by
          rw [← Real.rpow_mul hint_nn, one_div_mul_cancel (by positivity), Real.rpow_one]
        rw [h1]
        calc ((∫ ω, |X ω| ^ (q * n) ∂μ) ^ (1 / (q * n))) ^ (q * n)
          _ ≤ (K * (q * n) ^ (1 / q)) ^ (q * n) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hmom_n (by positivity)
          _ = K ^ (q * n) * ((q * n) ^ (1 / q)) ^ (q * n) :=
            Real.mul_rpow hK.le (Real.rpow_nonneg (by positivity) _)
          _ = (K ^ q) ^ n * (q * n) ^ n := by
            rw [Real.rpow_mul hK.le, Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show (1 / q) * (q * n) = (n : ℝ) by field_simp, Real.rpow_natCast]
          _ = (K ^ q * q) ^ n * (n : ℝ) ^ n := by
            rw [mul_pow, mul_pow]
            ring
      have hfact : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ (Real.exp 1) ^ n := by
        simpa [Real.exp_nat_mul] using
          Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
      calc ((lam ^ q) ^ n / (Nat.factorial n : ℝ)) * ∫ ω, |X ω| ^ (q * n) ∂μ
        _ ≤ ((lam ^ q) ^ n / (Nat.factorial n : ℝ)) * ((K ^ q * q) ^ n * (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = (lam ^ q * K ^ q * q) ^ n * ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
          rw [mul_pow, mul_pow]
          ring
        _ ≤ (lam ^ q * K ^ q * q) ^ n * (Real.exp 1) ^ n :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow, hlamq]
          congr 1
          dsimp [B]
          field_simp
    · exact le_rfl
  have hasm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
    (measurable_exp_mul_abs_rpow lam q).comp_aemeasurable hX |>.aestronglyMeasurable
  refine ⟨hasm_exp, ?_⟩
  have heq_tsum : (fun ω ↦ ‖Real.exp (lam ^ q * |X ω| ^ q)‖ₑ) =
      fun ω ↦ ∑' n : ℕ, ENNReal.ofReal ((lam ^ q * |X ω| ^ q) ^ n / (Nat.factorial n : ℝ)) := by
    ext ω
    have hexp : Real.exp (lam ^ q * |X ω| ^ q) =
        ∑' n : ℕ, (lam ^ q * |X ω| ^ q) ^ n / (Nat.factorial n : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact congr_fun NormedSpace.exp_eq_tsum_div (lam ^ q * |X ω| ^ q)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), hexp]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (Real.summable_pow_div_factorial _)
  rw [HasFiniteIntegral, heq_tsum, lintegral_tsum fun n ↦ by fun_prop]
  exact (tsum_le_tsum hterm_le).trans_lt hg_sum.tsum_ofReal_lt_top

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if its
tail probabilities satisfy `P(|X| > t) ≤ 2 * exp(-(t / K)^q)` for some `K > 0` and all
`t ≥ 0`. -/
theorem isSubweibull_iff_tail_bound [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      ∃ K > 0, ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-((t / K) ^ q)) :=
  ⟨fun h ↦ isSubweibull_to_tail_bound h,
    fun h ↦ mgf_rpow_bound_to_isSubweibull hq (tail_bound_to_mgf_rpow_bound hX hq h)⟩

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if its
`p`-th absolute moments satisfy `(E[|X|^p])^(1/p) ≤ K * p^(1/q)` for some `K > 0` and all
`p ≥ 1`. -/
theorem isSubweibull_iff_moment_bound [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω ↦ |X ω| ^ p) μ ∧
          (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / q) :=
  ⟨fun h ↦ isSubweibull_to_moment_bound hX h, fun h ↦ moment_bound_to_isSubweibull hX hq h⟩

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if there
exists `K > 0` such that `E[exp(lam^q * |X|^q)] ≤ exp(K^q * lam^q)` for all `0 < lam ≤ 1 / K`. -/
theorem isSubweibull_iff_mgf_rpow_bound [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      ∃ K > 0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 / K →
        Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ ∧
          ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ ≤ Real.exp (K ^ q * lam ^ q) :=
  ⟨fun h ↦ tail_bound_to_mgf_rpow_bound hX hq (isSubweibull_to_tail_bound h),
    fun h ↦ mgf_rpow_bound_to_isSubweibull hq h⟩

/-- Equivalence of the definition of a `q`-sub-Weibull random variable with its tail bound,
absolute moment growth bound, and local exponential moment bound for `|X|^q`. -/
theorem isSubweibull_tfae [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    List.TFAE [
      IsSubweibull q X μ,
      ∃ K > 0, ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-((t / K) ^ q)),
      ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω ↦ |X ω| ^ p) μ ∧
          (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / q),
      ∃ K > 0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 / K →
        Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ ∧
          ∫ ω, Real.exp (lam ^ q * |X ω| ^ q) ∂μ ≤ Real.exp (K ^ q * lam ^ q)
    ] := by
  tfae_have 1 ↔ 2 := isSubweibull_iff_tail_bound hX hq
  tfae_have 1 ↔ 3 := isSubweibull_iff_moment_bound hX hq
  tfae_have 1 ↔ 4 := isSubweibull_iff_mgf_rpow_bound hX hq
  tfae_finish

end Papers.arxiv_2407_11386
