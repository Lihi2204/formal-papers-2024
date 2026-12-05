module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Wasserstein Discrepancy, Weak Lipschitz Property, and Worst-Case Loss Bounds

This module formalizes the foundational notations, optimal-transport Wasserstein discrepancy,
ambiguity balls, cost functions, weak Lipschitz property, and primal/dual/regularization loss
bounds from *Wasserstein distributionally robust optimization and its tractable regularization
formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`), in Lean with
standard axioms.

Given a measurable space `Z` with measurable singletons, an empirical dataset `Z_data : Fin N → Z`
with probability weight vector `μ : Fin N → ℝ` (`MeasureTheory.IsWeightVec μ`), an exponent
`r ≥ 1`, an extended nonnegative cost function `d : Z → Z → ℝ≥0∞`, and a radius `δ ≥ 0`:

1. **Standing notations**: extended indicator `setIndicator`, right-continuous sign `paperSign`,
   and extended-real expectation `erealExpect` with Diracs, finite weighted probability measures,
   integrable functions, and finite convex mixtures.
2. **Wasserstein discrepancy and ambiguity ball**: `wassersteinDiscrepancy` defined via
   `TauCeti.transportCost`, singleton evaluation `wassersteinDiscrepancy_dirac_right`,
   ambiguity set `wassersteinBall`, and mixture convexity.
3. **Cost functions and weak Lipschitz property**: `IsCostFunction` and `IsWeakLipschitzAt`,
   compatibility with `LipschitzWith`, constancy at constant `0`, and automatic `L^r`
   integrability across every probability distribution in `wassersteinBall`.
4. **Worst-case loss quantities and primal/dual/regularization bounds**: `wdroWorstCase` (`𝒮`),
   `wdroWorstCaseReal`, `wdroDualBound` (`ℐ`), `wdroSingletonWorstCase` (`ℒ_i`),
   `wdroLowerBound` (`ℒ`), `wdroRegBound` (`𝒰`), weak duality `𝒮 ≤ ℐ`, and lower/upper/zero-slope
   and zero-radius bounds for `r`-power losses `ℓ z = ψ z ^ r`.

## Main declarations

- `Papers.arxiv_2402_03942.setIndicator`, `Papers.arxiv_2402_03942.paperSign`,
  `Papers.arxiv_2402_03942.erealExpect`, `Papers.arxiv_2402_03942.erealExpect_of_integrable`,
  `Papers.arxiv_2402_03942.erealExpect_finiteProbMeasure`,
  `Papers.arxiv_2402_03942.erealExpect_sum_smul`.
- `Papers.arxiv_2402_03942.wassersteinDiscrepancy`,
  `Papers.arxiv_2402_03942.wassersteinDiscrepancy_dirac_right`,
  `Papers.arxiv_2402_03942.wassersteinDiscrepancy_dirac_dirac`,
  `Papers.arxiv_2402_03942.wassersteinBall`,
  `Papers.arxiv_2402_03942.smul_add_smul_mem_wassersteinBall`,
  `Papers.arxiv_2402_03942.sum_smul_mem_wassersteinBall_finiteProbMeasure`.
- `Papers.arxiv_2402_03942.IsCostFunction`,
  `Papers.arxiv_2402_03942.wassersteinDiscrepancy_self_eq_zero`,
  `Papers.arxiv_2402_03942.IsWeakLipschitzAt`,
  `Papers.arxiv_2402_03942.isWeakLipschitzAt_univ_of_lipschitzWith`,
  `Papers.arxiv_2402_03942.eq_const_of_isWeakLipschitzAt_zero`.
- `Papers.arxiv_2402_03942.wdroWorstCase`, `Papers.arxiv_2402_03942.wdroWorstCaseReal`,
  `Papers.arxiv_2402_03942.wdroDualBound`, `Papers.arxiv_2402_03942.wdroSingletonWorstCase`,
  `Papers.arxiv_2402_03942.wdroLowerBound`, `Papers.arxiv_2402_03942.wdroRegBound`.
- `Papers.arxiv_2402_03942.integrable_rpow_of_mem_wassersteinBall`,
  `Papers.arxiv_2402_03942.wdroWorstCase_eq_coe_wdroWorstCaseReal`,
  `Papers.arxiv_2402_03942.wdroWorstCase_le_wdroDualBound`,
  `Papers.arxiv_2402_03942.erealExpect_le_wdroLowerBound`,
  `Papers.arxiv_2402_03942.wdroLowerBound_le_wdroWorstCase`,
  `Papers.arxiv_2402_03942.wdroWorstCase_le_wdroRegBound`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_le_wdroRegBound`,
  `Papers.arxiv_2402_03942.wdroWorstCase_eq_of_isWeakLipschitzAt_zero`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero`,
  `Papers.arxiv_2402_03942.wdroWorstCase_zero_radius`.

## Source correspondence

- Section 1 (Notations, lines 233–238): `setIndicator`, `paperSign`, `erealExpect`.
- Section 1 & Section 2 (eqs. `(2)`–`(4)`, lines 188–218, 241–258): `wassersteinDiscrepancy`,
  `wassersteinBall`, `wdroWorstCase`, `wdroDualBound`, `wdroRegBound`.
- Section 3, Lemma 3.1 & Appendix A.2:
  `wassersteinDiscrepancy_dirac_right`.
- Section 3, Definition 3.1 (lines 484–486): `IsCostFunction`.
- Section 3, Definition 3.2 (`\label{def:Lip}`, lines 490–499): `IsWeakLipschitzAt`,
  `isWeakLipschitzAt_univ_of_lipschitzWith`.
- Appendix A.1 (`\label{append:upper-bounds}`, lines 1510–1530):
  `wdroWorstCase_le_wdroDualBound`.
- Section 3.1, Theorem 3.1 (`\label{thm:main}`, lines 502–619):
  `erealExpect_le_wdroLowerBound`, `wdroLowerBound_le_wdroWorstCase`,
  `wdroWorstCase_le_wdroRegBound`, `wdroWorstCaseReal_le_wdroRegBound`,
  `wdroWorstCase_eq_of_isWeakLipschitzAt_zero`, `wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero`,
  `wdroWorstCase_zero_radius`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### 1. Standing notations -/

section Notations

/-- Extended indicator function `δ_S : Z → ℝ≥0∞`, taking `0` on `S` and `⊤` outside `S`. -/
def setIndicator {Z : Type*} (S : Set Z) (z : Z) : ℝ≥0∞ := by
  classical exact if z ∈ S then 0 else ⊤

/-- Definitional equation for `setIndicator`. -/
theorem setIndicator_def {Z : Type*} (S : Set Z) (z : Z) :
    setIndicator S z = @ite _ (z ∈ S) (Classical.propDecidable _) 0 ⊤ := rfl

/-- `setIndicator S z` vanishes when `z ∈ S`. -/
@[simp, grind =]
theorem setIndicator_of_mem {Z : Type*} {S : Set Z} {z : Z} (hz : z ∈ S) :
    setIndicator S z = 0 := by simp [setIndicator, hz]

/-- `setIndicator S z` equals `⊤` when `z ∉ S`. -/
@[simp, grind =]
theorem setIndicator_of_notMem {Z : Type*} {S : Set Z} {z : Z} (hz : z ∉ S) :
    setIndicator S z = ⊤ := by simp [setIndicator, hz]

/-- `setIndicator S` is measurable whenever `S` is a measurable set. -/
@[fun_prop]
theorem measurable_setIndicator {Z : Type*} [MeasurableSpace Z] {S : Set Z}
    (hS : MeasurableSet S) : Measurable (setIndicator S) := by
  classical
  change Measurable (fun z ↦ if z ∈ S then (0 : ℝ≥0∞) else ⊤)
  exact Measurable.ite hS measurable_const measurable_const

/-- Right-continuous sign function `sgn(t) = -1` for `t < 0` and `sgn(t) = 1` for `0 ≤ t`. -/
def paperSign (t : ℝ) : ℝ := if t < 0 then -1 else 1

/-- Definitional equation for `paperSign`. -/
theorem paperSign_def (t : ℝ) : paperSign t = if t < 0 then -1 else 1 := rfl

/-- `paperSign t = -1` when `t < 0`. -/
@[simp, grind =]
theorem paperSign_of_lt_zero {t : ℝ} (ht : t < 0) : paperSign t = -1 := ite_eq_left ht

/-- `paperSign t = 1` when `0 ≤ t`. -/
@[simp, grind =]
theorem paperSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : paperSign t = 1 :=
  ite_eq_right (not_lt_of_ge ht)

/-- The absolute value of `paperSign t` is always `1`. -/
@[simp, grind =]
theorem abs_paperSign (t : ℝ) : |paperSign t| = 1 := by
  rw [paperSign_def]; split_ifs <;> simp

/-- `paperSign t` squares to `1`. -/
@[simp, grind =]
theorem paperSign_mul_self (t : ℝ) : paperSign t * paperSign t = 1 := by
  rw [paperSign_def]; split_ifs <;> ring

/-- Multiplying `t` by `paperSign t` yields `|t|`. -/
@[simp, grind =]
theorem paperSign_mul_self_eq_abs (t : ℝ) : paperSign t * t = |t| := by
  rw [paperSign_def]
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (le_of_not_gt h)]; ring

/-- Moving `a` further in the direction `paperSign a` by `b ≥ 0` increases `|a|` by `b`. -/
theorem abs_add_paperSign_mul {a b : ℝ} (hb : 0 ≤ b) : |a + paperSign a * b| = |a| + b := by
  rw [paperSign_def]
  split_ifs with h
  · have ha : a + -1 * b < 0 := by linarith
    rw [abs_of_neg ha, abs_of_neg h]; ring
  · have ha : 0 ≤ a := le_of_not_gt h
    rw [one_mul, abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha]

/-- Extended-real expectation `E_P[f(Z)] ∈ [-∞, +∞]` of `f : Z → ℝ` under a measure `P`, defined as
the difference of the positive-part and negative-part Lebesgue integrals (with `⊤ - ⊤ = ⊥`). -/
def erealExpect {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (f : Z → ℝ) : EReal :=
  ((∫⁻ z, ENNReal.ofReal (f z) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ z, ENNReal.ofReal (-f z) ∂P : ℝ≥0∞) : EReal)

/-- Definitional equation for `erealExpect`. -/
theorem erealExpect_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (f : Z → ℝ) :
    erealExpect P f =
      ((∫⁻ z, ENNReal.ofReal (f z) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ z, ENNReal.ofReal (-f z) ∂P : ℝ≥0∞) : EReal) := rfl

/-- When `f` is Bochner integrable under `P`, `erealExpect P f` agrees with `(∫ z, f z ∂P : EReal)`.
-/
theorem erealExpect_of_integrable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {f : Z → ℝ}
    (hf : Integrable f P) : erealExpect P f = ((∫ z, f z ∂P : ℝ) : EReal) := by
  have hpos_lt : (∫⁻ z, ENNReal.ofReal (f z) ∂P) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hf.2
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hneg_lt : (∫⁻ z, ENNReal.ofReal (-f z) ∂P) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hf.2
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [erealExpect_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hpos_lt.ne, EReal.coe_ennreal_toReal hneg_lt.ne]

/-- For a nonnegative function `f`, `erealExpect P f` equals the lower Lebesgue integral cast to
`EReal`. -/
theorem erealExpect_of_nonneg {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {f : Z → ℝ}
    (hf : ∀ z, 0 ≤ f z) : erealExpect P f = ((∫⁻ z, ENNReal.ofReal (f z) ∂P : ℝ≥0∞) : EReal) := by
  have hneg : ∫⁻ z, ENNReal.ofReal (-f z) ∂P = 0 := by
    simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hf _))]
  rw [erealExpect_def, hneg, EReal.coe_ennreal_zero, sub_zero]

/-- Expectation under a Dirac measure evaluates `f` at the support point. -/
@[simp, grind =]
theorem erealExpect_dirac {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (z₀ : Z) (f : Z → ℝ) : erealExpect (Measure.dirac z₀) f = (f z₀ : EReal) :=
  erealExpect_of_integrable (integrable_dirac (by simp)) |>.trans (by simp)

/-- Expectation of a constant function under a probability measure equals that constant. -/
@[simp]
theorem erealExpect_const {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (c : ℝ) : erealExpect P (fun _ ↦ c) = (c : EReal) := by
  rw [erealExpect_of_integrable (integrable_const c), integral_const, probReal_univ, one_smul]

/-- Expectation under `MeasureTheory.finiteProbMeasure` with nonnegative weights reduces to the
finite weighted sum. -/
@[simp, grind =]
theorem erealExpect_finiteProbMeasure {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {ι : Type*} [Fintype ι] (x : ι → Z) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Z → ℝ) :
    erealExpect (MeasureTheory.finiteProbMeasure x w) f = ((∑ i, w i * f (x i) : ℝ) : EReal) := by
  rw [erealExpect_of_integrable (MeasureTheory.integrable_finiteProbMeasure x w f),
    MeasureTheory.integral_finiteProbMeasure x hw f]
  simp [smul_eq_mul]

/-- Pointwise monotonicity of `erealExpect`. -/
theorem erealExpect_mono {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {f g : Z → ℝ}
    (hfg : ∀ z, f z ≤ g z) : erealExpect P f ≤ erealExpect P g := by
  rw [erealExpect_def, erealExpect_def]
  refine EReal.sub_le_sub ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hfg z))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hfg z)))

private lemma coe_ennreal_ofReal_eq_coe {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

/-- Finite weighted-mixture linearity of `erealExpect` when every positively weighted component has
`⊥ < erealExpect (P i) f`. -/
theorem erealExpect_sum_smul {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Fintype ι]
    (P : ι → Measure Z) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : Z → ℝ}
    (hbot : ∀ i, w i ≠ 0 → ⊥ < erealExpect (P i) f) :
    erealExpect (∑ i, ENNReal.ofReal (w i) • P i) f =
      ∑ i, (w i : EReal) * erealExpect (P i) f := by
  have hneg_lt_top : ∀ i, ENNReal.ofReal (w i) * ∫⁻ z, ENNReal.ofReal (-f z) ∂P i < ⊤ := by
    intro i
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hb := hbot i hwi
      have hne_top : (∫⁻ z, ENNReal.ofReal (-f z) ∂P i) ≠ ⊤ := by
        intro htop
        rw [erealExpect_def, htop, EReal.coe_ennreal_top, EReal.sub_top] at hb
        exact lt_irrefl ⊥ hb
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hne_top.lt_top
  rw [erealExpect_def, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  classical
  have hind : ∀ s : Finset ι,
      (((∑ i ∈ s, ENNReal.ofReal (w i) * ∫⁻ z, ENNReal.ofReal (f z) ∂P i : ℝ≥0∞) : EReal) -
        ((∑ i ∈ s, ENNReal.ofReal (w i) * ∫⁻ z, ENNReal.ofReal (-f z) ∂P i : ℝ≥0∞) : EReal)) =
        ∑ i ∈ s, (w i : EReal) * erealExpect (P i) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
        EReal.coe_ennreal_add, EReal.coe_ennreal_add]
      have h1 : (((ENNReal.ofReal (w i) * ∫⁻ z, ENNReal.ofReal (-f z) ∂P i : ℝ≥0∞) : EReal)) ≠ ⊤ :=
        EReal.coe_ennreal_eq_top_iff.not.2 (hneg_lt_top i).ne
      rw [EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _)) (.inl h1), ih]
      congr 1
      rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, coe_ennreal_ofReal_eq_coe (hw i),
        erealExpect_def, EReal.mul_sub_of_nonneg_of_ne_top
          (EReal.coe_nonneg.2 (hw i)) (EReal.coe_ne_top _)]
  exact hind Finset.univ

/-- Binary convex-combination linearity of `erealExpect` when positively weighted components exceed
`⊥`. -/
theorem erealExpect_smul_add_smul {Z : Type*} [MeasurableSpace Z] (P₁ P₂ : Measure Z) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) {f : Z → ℝ} (hbot₁ : ν ≠ 0 → ⊥ < erealExpect P₁ f)
    (hbot₂ : 1 - ν ≠ 0 → ⊥ < erealExpect P₂ f) :
    erealExpect (ENNReal.ofReal ν • P₁ + ENNReal.ofReal (1 - ν) • P₂) f =
      (ν : EReal) * erealExpect P₁ f + ((1 - ν : ℝ) : EReal) * erealExpect P₂ f := by
  let P : Fin 2 → Measure Z := ![P₁, P₂]
  let w : Fin 2 → ℝ := ![ν, 1 - ν]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> [exact hν.1; exact sub_nonneg.2 hν.2]
  have hbot : ∀ i, w i ≠ 0 → ⊥ < erealExpect (P i) f := fun i ↦ by
    fin_cases i <;> [exact hbot₁; exact hbot₂]
  simpa [Fin.sum_univ_two, P, w] using erealExpect_sum_smul P hw hbot

end Notations

/-! ### 2. Wasserstein discrepancy, ambiguity ball, and singleton formula -/

section WassersteinDiscrepancy

variable {Z : Type*} [MeasurableSpace Z]

/-- Optimal-transport **Wasserstein discrepancy** `W_{d,r}(P, Q)` of order `r` with respect to an
extended nonnegative function `d : Z → Z → ℝ≥0∞`, defined as the `(1 / r)`-th power of
`TauCeti.transportCost (fun p ↦ d p.1 p.2 ^ r) P Q`. -/
def wassersteinDiscrepancy (d : Z → Z → ℝ≥0∞) (r : ℝ) (P Q : Measure Z) : ℝ≥0∞ :=
  (TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P Q) ^ (1 / r)

/-- Definitional equation for `wassersteinDiscrepancy`. -/
theorem wassersteinDiscrepancy_def (d : Z → Z → ℝ≥0∞) (r : ℝ) (P Q : Measure Z) :
    wassersteinDiscrepancy d r P Q =
      (TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P Q) ^ (1 / r) := rfl

/-- At `r = 1`, `wassersteinDiscrepancy d 1 P Q` coincides with `TauCeti.transportCost`. -/
@[simp, grind =]
theorem wassersteinDiscrepancy_one_eq_transportCost (d : Z → Z → ℝ≥0∞) (P Q : Measure Z) :
    wassersteinDiscrepancy d 1 P Q = TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2) P Q := by
  simp [wassersteinDiscrepancy_def]

/-- Raising `wassersteinDiscrepancy d r P Q` to a positive exponent `r` recovers the primal
transport cost of `d^r`. -/
theorem wassersteinDiscrepancy_rpow_eq_transportCost (d : Z → Z → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (P Q : Measure Z) :
    wassersteinDiscrepancy d r P Q ^ r =
      TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P Q := by
  rw [wassersteinDiscrepancy_def, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- Every coupling `π` of `P` and `Q` bounds `wassersteinDiscrepancy d r P Q` from above when
`1 ≤ r`. -/
theorem wassersteinDiscrepancy_le_of_isCoupling {d : Z → Z → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    {P Q : Measure Z} {π : Measure (Z × Z)} (hπ : TauCeti.IsCoupling π P Q) :
    wassersteinDiscrepancy d r P Q ≤ (∫⁻ p, d p.1 p.2 ^ r ∂π) ^ (1 / r) := by
  rw [wassersteinDiscrepancy_def]
  exact ENNReal.rpow_le_rpow (TauCeti.transportCost_le_lintegral hπ _) (by positivity)

/-- **Wasserstein discrepancy against a Dirac point mass**: for any probability measure `P`, point
`zHat : Z`, exponent `r : ℝ`, and jointly measurable `d : Z → Z → ℝ≥0∞`,
`W_{d,r}(P, δ_{zHat}) = (∫⁻ z, d z zHat ^ r ∂P) ^ (1 / r)`. -/
theorem wassersteinDiscrepancy_dirac_right (P : Measure Z) [IsProbabilityMeasure P] (zHat : Z)
    (r : ℝ) {d : Z → Z → ℝ≥0∞} (hd : Measurable fun p : Z × Z ↦ d p.1 p.2) :
    wassersteinDiscrepancy d r P (Measure.dirac zHat) =
      (∫⁻ z, d z zHat ^ r ∂P) ^ (1 / r) := by
  have hc : Measurable fun p : Z × Z ↦ d p.1 p.2 ^ r := hd.pow_const r
  rw [wassersteinDiscrepancy_def, TauCeti.transportCost_dirac_right hc zHat]

/-- Wasserstein discrepancy between two Dirac point masses equals `d z' z` for `1 ≤ r` and jointly
measurable `d`. -/
@[simp, grind =]
theorem wassersteinDiscrepancy_dirac_dirac (z' z : Z) {r : ℝ} (hr : 1 ≤ r) {d : Z → Z → ℝ≥0∞}
    (hd : Measurable fun p : Z × Z ↦ d p.1 p.2) :
    wassersteinDiscrepancy d r (Measure.dirac z') (Measure.dirac z) = d z' z := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hc : Measurable fun p : Z × Z ↦ d p.1 p.2 ^ r := hd.pow_const r
  rw [wassersteinDiscrepancy_def, TauCeti.transportCost_dirac_dirac hc z' z, ← ENNReal.rpow_mul,
    mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- The **Wasserstein ambiguity ball** `{P ∈ P(Z) | W_{d,r}(P, P₀) ≤ δ}` of radius `δ` centered at
`P₀`. -/
def wassersteinBall (d : Z → Z → ℝ≥0∞) (r : ℝ) (P₀ : Measure Z) (δ : ℝ) :
    Set (ProbabilityMeasure Z) :=
  {P : ProbabilityMeasure Z | wassersteinDiscrepancy d r P.toMeasure P₀ ≤ ENNReal.ofReal δ}

/-- Definitional equation for `wassersteinBall`. -/
theorem wassersteinBall_def (d : Z → Z → ℝ≥0∞) (r : ℝ) (P₀ : Measure Z) (δ : ℝ) :
    wassersteinBall d r P₀ δ =
      {P : ProbabilityMeasure Z | wassersteinDiscrepancy d r P.toMeasure P₀ ≤ ENNReal.ofReal δ} :=
  rfl

/-- Membership characterization for `wassersteinBall`. -/
@[simp, grind =]
theorem mem_wassersteinBall_iff {d : Z → Z → ℝ≥0∞} {r : ℝ} {P₀ : Measure Z} {δ : ℝ}
    {P : ProbabilityMeasure Z} :
    P ∈ wassersteinBall d r P₀ δ ↔
      wassersteinDiscrepancy d r P.toMeasure P₀ ≤ ENNReal.ofReal δ := Iff.rfl

/-- Convex combination of two probability measures with `ν ∈ [0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_smul_add_smul (P₁ P₂ : ProbabilityMeasure Z) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal ν • P₁.toMeasure + ENNReal.ofReal (1 - ν) • P₂.toMeasure) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hν.1 (sub_nonneg.2 hν.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Bundled convex combination `ν P₁ + (1 - ν) P₂` of two probability measures for `ν ∈ [0, 1]`. -/
def convexCombProbMeasure (P₁ P₂ : ProbabilityMeasure Z) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure Z :=
  ⟨ENNReal.ofReal ν • P₁.toMeasure + ENNReal.ofReal (1 - ν) • P₂.toMeasure,
    isProbabilityMeasure_smul_add_smul P₁ P₂ hν⟩

/-- Underlying measure of `convexCombProbMeasure`. -/
@[simp, grind =]
theorem toMeasure_convexCombProbMeasure (P₁ P₂ : ProbabilityMeasure Z) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    (convexCombProbMeasure P₁ P₂ hν).toMeasure =
      ENNReal.ofReal ν • P₁.toMeasure + ENNReal.ofReal (1 - ν) • P₂.toMeasure := rfl

/-- **Mixture convexity of `wassersteinBall`**: any convex combination `ν P₁ + (1 - ν) P₂` of two
distributions in `wassersteinBall d r P₀ δ` remains in `wassersteinBall d r P₀ δ` for `1 ≤ r` and
`0 ≤ δ`. -/
theorem smul_add_smul_mem_wassersteinBall {d : Z → Z → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    {P₀ : Measure Z} {δ : ℝ} (hδ : 0 ≤ δ) {P₁ P₂ : ProbabilityMeasure Z}
    (hP₁ : P₁ ∈ wassersteinBall d r P₀ δ) (hP₂ : P₂ ∈ wassersteinBall d r P₀ δ)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    convexCombProbMeasure P₁ P₂ hν ∈ wassersteinBall d r P₀ δ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [mem_wassersteinBall_iff, ← ENNReal.rpow_le_rpow_iff hr0,
    wassersteinDiscrepancy_rpow_eq_transportCost d hr0, ENNReal.ofReal_rpow_of_nonneg hδ hr0.le]
  have h1 : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P₁.toMeasure P₀ ≤
      ENNReal.ofReal (δ ^ r) := by
    rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0,
      ← ENNReal.ofReal_rpow_of_nonneg hδ hr0.le]
    exact ENNReal.rpow_le_rpow hP₁ hr0.le
  have h2 : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P₂.toMeasure P₀ ≤
      ENNReal.ofReal (δ ^ r) := by
    rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0,
      ← ENNReal.ofReal_rpow_of_nonneg hδ hr0.le]
    exact ENNReal.rpow_le_rpow hP₂ hr0.le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt1 : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P₁.toMeasure P₀ <
      ENNReal.ofReal (δ ^ r) + ε :=
    lt_of_le_of_lt h1 (ENNReal.lt_add_right ENNReal.ofReal_ne_top (by positivity))
  have hlt2 : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P₂.toMeasure P₀ <
      ENNReal.ofReal (δ ^ r) + ε :=
    lt_of_le_of_lt h2 (ENNReal.lt_add_right ENNReal.ofReal_ne_top (by positivity))
  obtain ⟨π₁, hπ₁, hcost₁⟩ := TauCeti.transportCost_lt_iff.1 hlt1
  obtain ⟨π₂, hπ₂, hcost₂⟩ := TauCeti.transportCost_lt_iff.1 hlt2
  have hcoup : TauCeti.IsCoupling (ENNReal.ofReal ν • π₁ + ENNReal.ofReal (1 - ν) • π₂)
      (convexCombProbMeasure P₁ P₂ hν).toMeasure P₀ := by
    have hsum : ENNReal.ofReal ν • P₀ + ENNReal.ofReal (1 - ν) • P₀ = P₀ := by
      rw [← add_smul, ← ENNReal.ofReal_add hν.1 (sub_nonneg.2 hν.2), add_sub_cancel,
        ENNReal.ofReal_one, one_smul]
    simpa [toMeasure_convexCombProbMeasure, hsum] using
      (hπ₁.smul (ENNReal.ofReal ν)).add (hπ₂.smul (ENNReal.ofReal (1 - ν)))
  calc
    TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r)
        (convexCombProbMeasure P₁ P₂ hν).toMeasure P₀
      ≤ ∫⁻ p, d p.1 p.2 ^ r ∂(ENNReal.ofReal ν • π₁ + ENNReal.ofReal (1 - ν) • π₂) :=
        TauCeti.transportCost_le_lintegral hcoup _
    _ = ENNReal.ofReal ν * (∫⁻ p, d p.1 p.2 ^ r ∂π₁) +
          ENNReal.ofReal (1 - ν) * (∫⁻ p, d p.1 p.2 ^ r ∂π₂) := by
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          smul_eq_mul, smul_eq_mul]
    _ ≤ ENNReal.ofReal ν * (ENNReal.ofReal (δ ^ r) + ε) +
          ENNReal.ofReal (1 - ν) * (ENNReal.ofReal (δ ^ r) + ε) := by gcongr
    _ = ENNReal.ofReal (δ ^ r) + ε := by
        rw [← add_mul, ← ENNReal.ofReal_add hν.1 (sub_nonneg.2 hν.2), add_sub_cancel,
          ENNReal.ofReal_one, one_mul]

/-- Finite weighted mixture of probability measures under a weight vector `IsWeightVec μ` is a
probability measure. -/
theorem isProbabilityMeasure_sum_smul {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (P : ι → ProbabilityMeasure Z) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (μ i) • (P i).toMeasure) := by
  refine ⟨?_⟩
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hμ.nonneg i), hμ.sum_eq_one, ENNReal.ofReal_one]

/-- Bundled finite weighted mixture `∑ i, μ_i P_i` of probability measures under `IsWeightVec μ`. -/
def mixtureProbMeasure {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (P : ι → ProbabilityMeasure Z) : ProbabilityMeasure Z :=
  ⟨∑ i, ENNReal.ofReal (μ i) • (P i).toMeasure, isProbabilityMeasure_sum_smul hμ P⟩

/-- Underlying measure of `mixtureProbMeasure`. -/
@[simp, grind =]
theorem toMeasure_mixtureProbMeasure {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (P : ι → ProbabilityMeasure Z) :
    (mixtureProbMeasure hμ P).toMeasure = ∑ i, ENNReal.ofReal (μ i) • (P i).toMeasure := rfl

/-- **Empirical mixture feasibility**: if each `P_i` lies within `δ` of the Dirac mass at `Z_data i`
under `wassersteinDiscrepancy d r`, then the weighted mixture `∑ i, μ_i P_i` lies in
`wassersteinBall d r (finiteProbMeasure Z_data μ) δ`. -/
theorem sum_smul_mem_wassersteinBall_finiteProbMeasure {ι : Type*}
    [Fintype ι] (Z_data : ι → Z) {μ : ι → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : Measurable fun p : Z × Z ↦ d p.1 p.2) {r : ℝ} (hr : 1 ≤ r)
    {δ : ℝ} (hδ : 0 ≤ δ) (P : ι → ProbabilityMeasure Z)
    (hP : ∀ i, wassersteinDiscrepancy d r (P i).toMeasure (Measure.dirac (Z_data i)) ≤
      ENNReal.ofReal δ) :
    mixtureProbMeasure hμ P ∈
      wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let π : Measure (Z × Z) :=
    ∑ i, ENNReal.ofReal (μ i) • ((P i).toMeasure.prod (Measure.dirac (Z_data i)))
  have hcoup : TauCeti.IsCoupling π (mixtureProbMeasure hμ P).toMeasure
      (MeasureTheory.finiteProbMeasure Z_data μ) := by
    classical
    have hind : ∀ s : Finset ι,
        TauCeti.IsCoupling
          (∑ i ∈ s, ENNReal.ofReal (μ i) • ((P i).toMeasure.prod (Measure.dirac (Z_data i))))
          (∑ i ∈ s, ENNReal.ofReal (μ i) • (P i).toMeasure)
          (∑ i ∈ s, ENNReal.ofReal (μ i) • Measure.dirac (Z_data i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
        exact ((TauCeti.isCoupling_prod (P i).toMeasure (Measure.dirac (Z_data i))).smul
          (ENNReal.ofReal (μ i))).add ih
    simpa [π, toMeasure_mixtureProbMeasure, MeasureTheory.finiteProbMeasure_def] using
      hind Finset.univ
  rw [mem_wassersteinBall_iff]
  refine (wassersteinDiscrepancy_le_of_isCoupling hr hcoup).trans ?_
  rw [← ENNReal.rpow_le_rpow_iff hr0, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hδ hr0.le]
  have hc : Measurable fun p : Z × Z ↦ d p.1 p.2 ^ r := hd.pow_const r
  have hlint : ∫⁻ p, d p.1 p.2 ^ r ∂π =
      ∑ i, ENNReal.ofReal (μ i) * ∫⁻ z, d z (Z_data i) ^ r ∂(P i).toMeasure := by
    simp only [π, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [lintegral_prod _ hc.aemeasurable]
    exact lintegral_congr fun z ↦
      lintegral_dirac' _ (hc.comp (measurable_const.prodMk measurable_id))
  rw [hlint]
  calc
    ∑ i, ENNReal.ofReal (μ i) * ∫⁻ z, d z (Z_data i) ^ r ∂(P i).toMeasure
      ≤ ∑ i, ENNReal.ofReal (μ i) * ENNReal.ofReal (δ ^ r) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        gcongr
        have hPi := hP i
        rw [wassersteinDiscrepancy_dirac_right (P i).toMeasure (Z_data i) r hd] at hPi
        have hPi' := ENNReal.rpow_le_rpow hPi hr0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hδ hr0.le] at hPi'
    _ = ENNReal.ofReal (δ ^ r) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hμ.nonneg i),
          hμ.sum_eq_one, ENNReal.ofReal_one, one_mul]

end WassersteinDiscrepancy

/-! ### 3. Cost functions and weak Lipschitz property -/

section CostAndWeakLipschitz

/-- A function `d : Z → Z → ℝ≥0∞` on a measurable space `Z` is a **cost function** if it is jointly
measurable on `Z × Z` and vanishes on the diagonal (`d z z = 0` for all `z`). -/
def IsCostFunction {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) : Prop :=
  Measurable (fun p : Z × Z ↦ d p.1 p.2) ∧ ∀ z : Z, d z z = 0

/-- Definitional equation for `IsCostFunction`. -/
theorem isCostFunction_def {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) :
    IsCostFunction d = (Measurable (fun p : Z × Z ↦ d p.1 p.2) ∧ ∀ z : Z, d z z = 0) := rfl

/-- Characterization of `IsCostFunction`. -/
@[simp, grind =]
theorem isCostFunction_iff {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞} :
    IsCostFunction d ↔ Measurable (fun p : Z × Z ↦ d p.1 p.2) ∧ ∀ z : Z, d z z = 0 := Iff.rfl

/-- Joint measurability of a cost function. -/
theorem IsCostFunction.measurable {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : IsCostFunction d) : Measurable (fun p : Z × Z ↦ d p.1 p.2) := hd.1

/-- Diagonal vanishing of a cost function. -/
theorem IsCostFunction.self_eq_zero {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : IsCostFunction d) (z : Z) : d z z = 0 := hd.2 z

/-- Under `IsCostFunction d` and `1 ≤ r`, the Wasserstein discrepancy from any measure `P` to itself
is `0`. -/
theorem wassersteinDiscrepancy_self_eq_zero {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) (P : Measure Z) :
    wassersteinDiscrepancy d r P P = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  refine nonpos_iff_eq_zero.1 ?_
  refine (wassersteinDiscrepancy_le_of_isCoupling hr (Measure.isCoupling_diagonalCoupling P)).trans
    ?_
  have hc : Measurable fun p : Z × Z ↦ d p.1 p.2 ^ r := hd.measurable.pow_const r
  have hdiag : ∫⁻ p, d p.1 p.2 ^ r ∂P.diagonalCoupling = 0 := by
    rw [← (Measure.measurePreserving_diagonal P).map_eq,
      lintegral_map hc (Measure.measurePreserving_diagonal P).measurable]
    simp [hd.self_eq_zero, ENNReal.zero_rpow_of_pos hr0]
  rw [hdiag, ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)]

/-- Under `IsCostFunction d` and `1 ≤ r`, the center `P₀` belongs to its own Wasserstein ball
`wassersteinBall d r P₀.toMeasure δ` for any `δ : ℝ`. -/
theorem self_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) (P₀ : ProbabilityMeasure Z) (δ : ℝ) :
    P₀ ∈ wassersteinBall d r P₀.toMeasure δ := by
  rw [mem_wassersteinBall_iff, wassersteinDiscrepancy_self_eq_zero hd hr]; exact zero_le

/-- Under `IsCostFunction d` and `1 ≤ r`, the Wasserstein ball around any probability measure is
nonempty. -/
theorem nonempty_wassersteinBall {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) (P₀ : ProbabilityMeasure Z) (δ : ℝ) :
    (wassersteinBall d r P₀.toMeasure δ).Nonempty := ⟨P₀, self_mem_wassersteinBall hd hr P₀ δ⟩

/-- **Weak `(L, d)`-Lipschitz property at a subset `S ⊆ Z`**: `0 ≤ L` and for every anchor `z ∈ S`
and every `z' : Z`, `ENNReal.ofReal |f z' - f z| ≤ ENNReal.ofReal L * d z' z` (respecting the
extended-arithmetic convention `0 * ∞ = 0` when `L = 0` and `d z' z = ⊤`). -/
def IsWeakLipschitzAt {Z : Type*} (d : Z → Z → ℝ≥0∞) (S : Set Z) (L : ℝ) (f : Z → ℝ) : Prop :=
  0 ≤ L ∧ ∀ z ∈ S, ∀ z' : Z, ENNReal.ofReal |f z' - f z| ≤ ENNReal.ofReal L * d z' z

/-- Definitional equation for `IsWeakLipschitzAt`. -/
theorem isWeakLipschitzAt_def {Z : Type*} (d : Z → Z → ℝ≥0∞) (S : Set Z) (L : ℝ) (f : Z → ℝ) :
    IsWeakLipschitzAt d S L f =
      (0 ≤ L ∧ ∀ z ∈ S, ∀ z' : Z, ENNReal.ofReal |f z' - f z| ≤ ENNReal.ofReal L * d z' z) := rfl

/-- Characterization of `IsWeakLipschitzAt`. -/
@[simp, grind =]
theorem isWeakLipschitzAt_iff {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z} {L : ℝ} {f : Z → ℝ} :
    IsWeakLipschitzAt d S L f ↔
      0 ≤ L ∧ ∀ z ∈ S, ∀ z' : Z, ENNReal.ofReal |f z' - f z| ≤ ENNReal.ofReal L * d z' z := Iff.rfl

/-- The weak Lipschitz constant `L` is nonnegative. -/
theorem IsWeakLipschitzAt.nonneg {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z} {L : ℝ} {f : Z → ℝ}
    (h : IsWeakLipschitzAt d S L f) : 0 ≤ L := h.1

/-- Pointwise inequality of `IsWeakLipschitzAt`. -/
theorem IsWeakLipschitzAt.bound {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z} {L : ℝ} {f : Z → ℝ}
    (h : IsWeakLipschitzAt d S L f) {z : Z} (hz : z ∈ S) (z' : Z) :
    ENNReal.ofReal |f z' - f z| ≤ ENNReal.ofReal L * d z' z := h.2 z hz z'

/-- Antitonicity of `IsWeakLipschitzAt` in the anchor set `S`. -/
theorem IsWeakLipschitzAt.mono_set {Z : Type*} {d : Z → Z → ℝ≥0∞} {S T : Set Z} (hST : T ⊆ S)
    {L : ℝ} {f : Z → ℝ} (h : IsWeakLipschitzAt d S L f) :
    IsWeakLipschitzAt d T L f := ⟨h.1, fun z hz z' ↦ h.2 z (hST hz) z'⟩

/-- Monotonicity of `IsWeakLipschitzAt` in the Lipschitz constant `L`. -/
theorem IsWeakLipschitzAt.mono_const {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z} {L L' : ℝ}
    (hLL' : L ≤ L') {f : Z → ℝ} (h : IsWeakLipschitzAt d S L f) :
    IsWeakLipschitzAt d S L' f := ⟨h.1.trans hLL', fun z hz z' ↦ (h.2 z hz z').trans (by gcongr)⟩

/-- Every classically `K`-Lipschitz real-valued function on a `PseudoEMetricSpace` is weakly
`(K, edist)`-Lipschitz on `Set.univ`. -/
theorem isWeakLipschitzAt_univ_of_lipschitzWith {Z : Type*} [PseudoEMetricSpace Z] {K : ℝ≥0}
    {f : Z → ℝ} (hf : LipschitzWith K f) : IsWeakLipschitzAt edist Set.univ (K : ℝ) f := by
  refine ⟨K.coe_nonneg, fun z _ z' ↦ ?_⟩
  rw [ENNReal.ofReal_coe_nnreal, ← Real.dist_eq, ← edist_dist]; exact hf z' z

/-- If `f` is weakly `(0, d)`-Lipschitz at a nonempty subset `S ⊆ Z`, then `f` is constant on all
of `Z` (since `0 * ∞ = 0` in `ℝ≥0∞`). -/
theorem eq_const_of_isWeakLipschitzAt_zero {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z}
    (hS : S.Nonempty) {f : Z → ℝ} (hf : IsWeakLipschitzAt d S 0 f) (z' z : Z) :
    f z' = f z := by
  obtain ⟨z₀, hz₀⟩ := hS
  have key : ∀ w : Z, f w = f z₀ := fun w ↦ by
    have hb := hf.bound hz₀ w
    simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
      abs_nonpos_iff, sub_eq_zero] at hb
    exact hb
  exact (key z').trans (key z).symm

end CostAndWeakLipschitz

/-! ### 4. Worst-case loss quantities, integrability, Appendix A.1, and Theorem 3.1 -/

section BoundsAndMainTheorem

/-- Primal **WDRO worst-case expected loss** `𝒮 = sup_{P : W_{d,r}(P, P₀) ≤ δ} E_P[ℓ(Z)]` valued
in `EReal`. -/
def wdroWorstCase {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ) (P₀ : Measure Z)
    (δ : ℝ) (ℓ : Z → ℝ) : EReal :=
  ⨆ P ∈ wassersteinBall d r P₀ δ, erealExpect P.toMeasure ℓ

/-- Definitional equation for `wdroWorstCase`. -/
theorem wdroWorstCase_def {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ)
    (P₀ : Measure Z) (δ : ℝ) (ℓ : Z → ℝ) :
    wdroWorstCase d r P₀ δ ℓ = ⨆ P ∈ wassersteinBall d r P₀ δ, erealExpect P.toMeasure ℓ := rfl

/-- Real-valued **WDRO worst-case expected loss** `sSup {∫ ℓ dP | P ∈ wassersteinBall d r P₀ δ}`.
-/
def wdroWorstCaseReal {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ) (P₀ : Measure Z)
    (δ : ℝ) (ℓ : Z → ℝ) : ℝ :=
  sSup ((fun P : ProbabilityMeasure Z ↦ ∫ z, ℓ z ∂P.toMeasure) '' wassersteinBall d r P₀ δ)

/-- Definitional equation for `wdroWorstCaseReal`. -/
theorem wdroWorstCaseReal_def {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ)
    (P₀ : Measure Z) (δ : ℝ) (ℓ : Z → ℝ) :
    wdroWorstCaseReal d r P₀ δ ℓ =
      sSup ((fun P : ProbabilityMeasure Z ↦ ∫ z, ℓ z ∂P.toMeasure) ''
        wassersteinBall d r P₀ δ) := rfl

/-- Univariate **WDRO dual upper bound**
`ℐ = inf_{ρ ≥ 0} {ρ δ^r + ∑_{i=1}^N μ_i sup_{z'} (ℓ(z') - ρ d(z', Z^{(i)})^r)}` valued in `EReal`,
using `ENNReal.ofReal ρ * d z' (Z_data i) ^ r` so that `0 * ∞ = 0` at `ρ = 0`. -/
def wdroDualBound {Z : Type*} {N : ℕ} (Z_data : Fin N → Z) (μ : Fin N → ℝ) (d : Z → Z → ℝ≥0∞)
    (r δ : ℝ) (ℓ : Z → ℝ) : EReal :=
  ⨅ (ρ : ℝ) (_ : 0 ≤ ρ),
    ((ρ * δ ^ r : ℝ) : EReal) +
      ∑ i : Fin N,
        (μ i : EReal) *
          (⨆ z' : Z, (ℓ z' : EReal) - ((ENNReal.ofReal ρ * d z' (Z_data i) ^ r : ℝ≥0∞) : EReal))

/-- Definitional equation for `wdroDualBound`. -/
theorem wdroDualBound_def {Z : Type*} {N : ℕ} (Z_data : Fin N → Z) (μ : Fin N → ℝ)
    (d : Z → Z → ℝ≥0∞) (r δ : ℝ) (ℓ : Z → ℝ) :
    wdroDualBound Z_data μ d r δ ℓ =
      ⨅ (ρ : ℝ) (_ : 0 ≤ ρ),
        ((ρ * δ ^ r : ℝ) : EReal) +
          ∑ i : Fin N,
            (μ i : EReal) *
              (⨆ z' : Z,
                (ℓ z' : EReal) - ((ENNReal.ofReal ρ * d z' (Z_data i) ^ r : ℝ≥0∞) : EReal)) := rfl

/-- **Singleton worst-case loss** `ℒ_i = sup_{P : W_{d,r}(P, δ_{z₀}) ≤ δ} E_P[ℓ(Z)]`. -/
def wdroSingletonWorstCase {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ) (z₀ : Z)
    (δ : ℝ) (ℓ : Z → ℝ) : EReal := wdroWorstCase d r (Measure.dirac z₀) δ ℓ

/-- Definitional equation for `wdroSingletonWorstCase`. -/
theorem wdroSingletonWorstCase_def {Z : Type*} [MeasurableSpace Z] (d : Z → Z → ℝ≥0∞) (r : ℝ)
    (z₀ : Z) (δ : ℝ) (ℓ : Z → ℝ) :
    wdroSingletonWorstCase d r z₀ δ ℓ = wdroWorstCase d r (Measure.dirac z₀) δ ℓ := rfl

/-- **Weighted singleton lower bound** `ℒ = ∑_{i=1}^N μ_i ℒ_i`. -/
def wdroLowerBound {Z : Type*} [MeasurableSpace Z] {N : ℕ} (Z_data : Fin N → Z) (μ : Fin N → ℝ)
    (d : Z → Z → ℝ≥0∞) (r δ : ℝ) (ℓ : Z → ℝ) : EReal :=
  ∑ i : Fin N, (μ i : EReal) * wdroSingletonWorstCase d r (Z_data i) δ ℓ

/-- Definitional equation for `wdroLowerBound`. -/
theorem wdroLowerBound_def {Z : Type*} [MeasurableSpace Z] {N : ℕ} (Z_data : Fin N → Z)
    (μ : Fin N → ℝ) (d : Z → Z → ℝ≥0∞) (r δ : ℝ) (ℓ : Z → ℝ) :
    wdroLowerBound Z_data μ d r δ ℓ =
      ∑ i : Fin N, (μ i : EReal) * wdroSingletonWorstCase d r (Z_data i) δ ℓ := rfl

/-- **Tractable regularization upper bound** `𝒰 = ((E_{P₀}[ℓ(Z)])^{1/r} + L δ)^r` valued in `ℝ`. -/
def wdroRegBound {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) (r L δ : ℝ) (ℓ : Z → ℝ) : ℝ :=
  ((∫ z, ℓ z ∂P₀) ^ (1 / r) + L * δ) ^ r

/-- Definitional equation for `wdroRegBound`. -/
theorem wdroRegBound_def {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) (r L δ : ℝ)
    (ℓ : Z → ℝ) : wdroRegBound P₀ r L δ ℓ = ((∫ z, ℓ z ∂P₀) ^ (1 / r) + L * δ) ^ r := rfl

/-- At exponent `r = 1`, `wdroRegBound P₀ 1 L δ ℓ` simplifies to `∫ z, ℓ z ∂P₀ + L * δ`. -/
@[simp, grind =]
theorem wdroRegBound_one {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) (L δ : ℝ) (ℓ : Z → ℝ) :
    wdroRegBound P₀ 1 L δ ℓ = ∫ z, ℓ z ∂P₀ + L * δ := by simp [wdroRegBound_def]

/-- When `L = 0` and `(r = 1 ∨ ∀ z, 0 ≤ ℓ z)`, `wdroRegBound P₀ r 0 δ ℓ` equals `∫ z, ℓ z ∂P₀`. -/
theorem wdroRegBound_zero_lip {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) {r : ℝ}
    (hr : 1 ≤ r) (δ : ℝ) {ℓ : Z → ℝ} (hℓ : r = 1 ∨ ∀ z, 0 ≤ ℓ z) :
    wdroRegBound P₀ r 0 δ ℓ = ∫ z, ℓ z ∂P₀ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases hℓ with rfl | hℓ0
  · simp
  · rw [wdroRegBound_def, zero_mul, add_zero, ← Real.rpow_mul (integral_nonneg hℓ0),
      one_div_mul_cancel hr0.ne', Real.rpow_one]

/-- When `δ = 0` and `(r = 1 ∨ ∀ z, 0 ≤ ℓ z)`, `wdroRegBound P₀ r L 0 ℓ` equals `∫ z, ℓ z ∂P₀`. -/
theorem wdroRegBound_zero_radius {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) {r : ℝ}
    (hr : 1 ≤ r) (L : ℝ) {ℓ : Z → ℝ} (hℓ : r = 1 ∨ ∀ z, 0 ≤ ℓ z) :
    wdroRegBound P₀ r L 0 ℓ = ∫ z, ℓ z ∂P₀ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases hℓ with rfl | hℓ0
  · simp
  · rw [wdroRegBound_def, mul_zero, add_zero, ← Real.rpow_mul (integral_nonneg hℓ0),
      one_div_mul_cancel hr0.ne', Real.rpow_one]

/-- General bridge from `wdroWorstCase` (`EReal`) to `wdroWorstCaseReal` (`ℝ`) whenever the
Wasserstein ball is nonempty, `ℓ` is integrable on every distribution in the ball, and the real
expectations on the ball are bounded above. -/
theorem wdroWorstCase_eq_coe_wdroWorstCaseReal_of_bddAbove {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} {r : ℝ} {P₀ : Measure Z} {δ : ℝ} {ℓ : Z → ℝ}
    (hne : (wassersteinBall d r P₀ δ).Nonempty)
    (hint : ∀ P ∈ wassersteinBall d r P₀ δ, Integrable ℓ P.toMeasure)
    (hbdd : BddAbove
      ((fun P : ProbabilityMeasure Z ↦ ∫ z, ℓ z ∂P.toMeasure) '' wassersteinBall d r P₀ δ)) :
    wdroWorstCase d r P₀ δ ℓ = (wdroWorstCaseReal d r P₀ δ ℓ : EReal) := by
  rw [wdroWorstCase_def, wdroWorstCaseReal_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun P hP ↦ ?_
    rw [erealExpect_of_integrable (hint P hP), EReal.coe_le_coe_iff]
    exact le_csSup hbdd ⟨P, hP, rfl⟩
  · set M : EReal := ⨆ P ∈ wassersteinBall d r P₀ δ, erealExpect P.toMeasure ℓ
    obtain ⟨P₁, hP₁⟩ := id hne
    have hM_bot : M ≠ ⊥ := by
      have hle : ((∫ z, ℓ z ∂P₁.toMeasure : ℝ) : EReal) ≤ M := by
        rw [← erealExpect_of_integrable (hint P₁ hP₁)]
        exact le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) P₁ hP₁
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    by_cases hM_top : M = ⊤
    · rw [hM_top]; exact le_top
    · rw [← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hM_top hM_bot,
        ← erealExpect_of_integrable (hint P hP)]
      exact le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) P hP

/-! #### Core coupling & Minkowski estimates on the Wasserstein ball -/

private lemma measurable_rpow_loss {Z : Type*} [MeasurableSpace Z] {r : ℝ} (hr0 : 0 ≤ r)
    {ψ : Z → ℝ} (hψ : Measurable ψ) : Measurable fun z ↦ ψ z ^ r :=
  (Real.continuous_rpow_const hr0).measurable.comp hψ

private lemma ae_snd_mem_range_of_isCoupling_finiteProbMeasure {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) (μ : Fin N → ℝ)
    {P : Measure Z} {π : Measure (Z × Z)}
    (hπ : TauCeti.IsCoupling π P (MeasureTheory.finiteProbMeasure Z_data μ)) :
    ∀ᵐ p ∂π, p.2 ∈ Set.range Z_data := by
  have hmeas_range : MeasurableSet (Set.range Z_data) := by
    rw [show Set.range Z_data = ⋃ i : Fin N, {Z_data i} by ext; simp [eq_comm]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_singleton (Z_data i)
  refine mem_ae_iff.2 ?_
  have hcompl : {p : Z × Z | p.2 ∈ Set.range Z_data}ᶜ = Set.univ ×ˢ (Set.range Z_data)ᶜ := by
    ext ⟨z₁, z₂⟩; simp
  rw [hcompl, hπ.measure_univ_prod hmeas_range.compl,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma exists_isCoupling_lintegral_lt_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r) {P₀ : Measure Z} {δ : ℝ} (hδ : 0 ≤ δ)
    {P : ProbabilityMeasure Z} (hP : P ∈ wassersteinBall d r P₀ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Measure (Z × Z), TauCeti.IsCoupling π P.toMeasure P₀ ∧
      ∫⁻ p, d p.1 p.2 ^ r ∂π < ENNReal.ofReal ((δ + ε) ^ r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlt_enn : ENNReal.ofReal δ < ENNReal.ofReal (δ + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hlt_cost : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P.toMeasure P₀ <
      ENNReal.ofReal ((δ + ε) ^ r) := by
    rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0,
      ← ENNReal.ofReal_rpow_of_nonneg (by linarith) hr0.le]
    exact lt_of_le_of_lt (ENNReal.rpow_le_rpow hP hr0.le) (ENNReal.rpow_lt_rpow hlt_enn hr0)
  exact TauCeti.transportCost_lt_iff.1 hlt_cost

private lemma integrable_and_integral_le_of_isCoupling {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {L η : ℝ} (hη : 0 ≤ η) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    {P : Measure Z} [IsProbabilityMeasure P] {π : Measure (Z × Z)}
    (hπ : TauCeti.IsCoupling π P (MeasureTheory.finiteProbMeasure Z_data μ))
    (hcost : ∫⁻ p, d p.1 p.2 ^ r ∂π ≤ ENNReal.ofReal (η ^ r)) :
    Integrable (fun z ↦ ψ z ^ r) P ∧
      ∫ z, ψ z ^ r ∂P ≤
        ((∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) + L * η) ^ r := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have _ : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hae_range : ∀ᵐ p ∂π, p.2 ∈ Set.range Z_data :=
    ae_snd_mem_range_of_isCoupling_finiteProbMeasure Z_data μ hπ
  have hv_meas : Measurable fun p : Z × Z ↦ |ψ p.1 - ψ p.2| :=
    continuous_abs.measurable.comp
      ((hψ_meas.comp measurable_fst).sub (hψ_meas.comp measurable_snd))
  rcases hψ_sign with rfl | hψ0
  · simp only [Real.rpow_one, div_self one_ne_zero, ENNReal.rpow_one] at hcost ⊢
    have hu_int : Integrable (fun p : Z × Z ↦ ψ p.2) π :=
      hπ.integrable_comp_snd (MeasureTheory.integrable_finiteProbMeasure Z_data μ ψ)
    have hv_lint : ∫⁻ p, ENNReal.ofReal |ψ p.1 - ψ p.2| ∂π ≤
        ENNReal.ofReal L * ENNReal.ofReal η := calc
      ∫⁻ p, ENNReal.ofReal |ψ p.1 - ψ p.2| ∂π
        ≤ ∫⁻ p, ENNReal.ofReal L * d p.1 p.2 ∂π :=
          lintegral_mono_ae (hae_range.mono fun p hp ↦ hLip.bound hp p.1)
      _ = ENNReal.ofReal L * ∫⁻ p, d p.1 p.2 ∂π := lintegral_const_mul _ hd.measurable
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal η := by gcongr
    have hv_int : Integrable (fun p : Z × Z ↦ |ψ p.1 - ψ p.2|) π := by
      refine ⟨hv_meas.aestronglyMeasurable, lt_of_le_of_lt ?_ (lt_of_le_of_lt hv_lint
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
      refine lintegral_mono fun p ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    have hψ1_int : Integrable (fun p : Z × Z ↦ ψ p.1) π := by
      refine (hu_int.abs.add hv_int).mono' (hψ_meas.comp measurable_fst).aestronglyMeasurable ?_
      exact Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using abs_add_le (ψ p.2) (ψ p.1 - ψ p.2)
    have hψP_int : Integrable ψ P :=
      (hπ.measurePreserving_fst.integrable_comp hψ_meas.aestronglyMeasurable).1 hψ1_int
    refine ⟨hψP_int, ?_⟩
    have hv_real : ∫ p, |ψ p.1 - ψ p.2| ∂π ≤ L * η := by
      have hof : ENNReal.ofReal (∫ p, |ψ p.1 - ψ p.2| ∂π) ≤ ENNReal.ofReal (L * η) := by
        rw [ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
          ENNReal.ofReal_mul hLip.nonneg]
        exact hv_lint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hLip.nonneg hη)).1 hof
    calc
      ∫ z, ψ z ∂P = ∫ p, ψ p.1 ∂π := (hπ.integral_comp_fst hψ_meas.aestronglyMeasurable).symm
      _ ≤ ∫ p, (ψ p.2 + |ψ p.1 - ψ p.2|) ∂π :=
          integral_mono hψ1_int (hu_int.add hv_int) fun p ↦ by
            linarith [le_abs_self (ψ p.1 - ψ p.2)]
      _ = ∫ p, ψ p.2 ∂π + ∫ p, |ψ p.1 - ψ p.2| ∂π := integral_add hu_int hv_int
      _ = ∫ z, ψ z ∂P_N + ∫ p, |ψ p.1 - ψ p.2| ∂π := by
          rw [hπ.integral_comp_snd hψ_meas.aestronglyMeasurable]
      _ ≤ ∫ z, ψ z ∂P_N + L * η := by linarith
  · let p_exp : ℝ≥0∞ := ENNReal.ofReal r
    have hp1 : 1 ≤ p_exp := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
    have hp0 : p_exp ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hptop : p_exp ≠ ⊤ := ENNReal.ofReal_ne_top
    have hptoReal : p_exp.toReal = r := ENNReal.toReal_ofReal hr0.le
    let u : Z × Z → ℝ := fun q ↦ ψ q.2
    let v : Z × Z → ℝ := fun q ↦ |ψ q.1 - ψ q.2|
    have hu_meas : AEStronglyMeasurable u π := (hψ_meas.comp measurable_snd).aestronglyMeasurable
    have hv_aemeas : AEStronglyMeasurable v π := hv_meas.aestronglyMeasurable
    have hℓ_meas : Measurable fun z ↦ ψ z ^ r := measurable_rpow_loss hr0.le hψ_meas
    have hℓ_nonneg : ∀ z, 0 ≤ ψ z ^ r := fun z ↦ Real.rpow_nonneg (hψ0 z) r
    have hint_PN : Integrable (fun z ↦ ψ z ^ r) P_N :=
      MeasureTheory.integrable_finiteProbMeasure Z_data μ _
    have hu_norm : eLpNorm u p_exp π = ENNReal.ofReal ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu_meas, hptoReal]
      have h1 : (∫⁻ q, ‖u q‖ₑ ^ r ∂π) = ∫⁻ q, ENNReal.ofReal (ψ q.2 ^ r) ∂π := by
        refine lintegral_congr fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal (hψ0 q.2), ENNReal.ofReal_rpow_of_nonneg (hψ0 q.2) hr0.le]
      rw [h1, hπ.lintegral_comp_snd hℓ_meas.ennreal_ofReal.aemeasurable,
        ← ofReal_integral_eq_lintegral_ofReal hint_PN (Eventually.of_forall hℓ_nonneg),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hℓ_nonneg) (by positivity)]
    have hv_norm : eLpNorm v p_exp π ≤ ENNReal.ofReal (L * η) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hv_aemeas, hptoReal]
      have h1 : ∫⁻ q, ‖v q‖ₑ ^ r ∂π ≤ ENNReal.ofReal (L ^ r) * ENNReal.ofReal (η ^ r) := calc
        ∫⁻ q, ‖v q‖ₑ ^ r ∂π
          ≤ ∫⁻ q, ENNReal.ofReal (L ^ r) * d q.1 q.2 ^ r ∂π := by
            refine lintegral_mono_ae (hae_range.mono fun q hq ↦ ?_)
            rw [Real.eNorm_eq_ofReal (abs_nonneg _),
              ← ENNReal.ofReal_rpow_of_nonneg hLip.nonneg hr0.le,
              ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
            exact ENNReal.rpow_le_rpow (hLip.bound hq q.1) hr0.le
        _ = ENNReal.ofReal (L ^ r) * ∫⁻ q, d q.1 q.2 ^ r ∂π :=
            lintegral_const_mul _ (hd.measurable.pow_const r)
        _ ≤ ENNReal.ofReal (L ^ r) * ENNReal.ofReal (η ^ r) := by gcongr
      calc
        (∫⁻ q, ‖v q‖ₑ ^ r ∂π) ^ (1 / r)
          ≤ (ENNReal.ofReal (L ^ r) * ENNReal.ofReal (η ^ r)) ^ (1 / r) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ENNReal.ofReal (L * η) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hLip.nonneg r),
              ← Real.mul_rpow hLip.nonneg hη,
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (mul_nonneg hLip.nonneg hη) r)
                (by positivity),
              ← Real.rpow_mul (mul_nonneg hLip.nonneg hη), mul_one_div_cancel hr0.ne',
              Real.rpow_one]
    have hψ1_norm : (∫⁻ z, ENNReal.ofReal (ψ z ^ r) ∂P) ^ (1 / r) ≤
        ENNReal.ofReal ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * η) := by
      have hmeas1 : AEStronglyMeasurable (fun q : Z × Z ↦ ψ q.1) π :=
        (hψ_meas.comp measurable_fst).aestronglyMeasurable
      have hlhs : (∫⁻ z, ENNReal.ofReal (ψ z ^ r) ∂P) ^ (1 / r) =
          eLpNorm (fun q : Z × Z ↦ ψ q.1) p_exp π := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas1, hptoReal,
          ← hπ.lintegral_comp_fst hℓ_meas.ennreal_ofReal.aemeasurable]
        congr 1
        refine lintegral_congr fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal (hψ0 q.1), ENNReal.ofReal_rpow_of_nonneg (hψ0 q.1) hr0.le]
      rw [hlhs, ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg hℓ_nonneg) _)
        (mul_nonneg hLip.nonneg hη)]
      calc
        eLpNorm (fun q : Z × Z ↦ ψ q.1) p_exp π
          ≤ eLpNorm (u + v) p_exp π := by
            refine eLpNorm_mono_eNorm hmeas1 fun q ↦ ?_
            have hle_real : ψ q.1 ≤ u q + v q := by
              dsimp [u, v]; linarith [le_abs_self (ψ q.1 - ψ q.2)]
            have huv_nn : 0 ≤ (u + v) q := (hψ0 q.1).trans hle_real
            rw [Real.eNorm_eq_ofReal (hψ0 q.1), Real.eNorm_eq_ofReal huv_nn]
            exact ENNReal.ofReal_le_ofReal hle_real
        _ ≤ eLpNorm u p_exp π + eLpNorm v p_exp π := eLpNorm_add_le hp1
        _ ≤ ENNReal.ofReal ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r)) + ENNReal.ofReal (L * η) := by
            rw [hu_norm]; gcongr
    have hlint_le : ∫⁻ z, ENNReal.ofReal (ψ z ^ r) ∂P ≤
        ENNReal.ofReal (((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * η) ^ r) := by
      have hpow := ENNReal.rpow_le_rpow hψ1_norm hr0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg
          (add_nonneg (Real.rpow_nonneg (integral_nonneg hℓ_nonneg) _)
            (mul_nonneg hLip.nonneg hη)) hr0.le] at hpow
    have hint_P : Integrable (fun z ↦ ψ z ^ r) P := by
      refine ⟨hℓ_meas.aestronglyMeasurable, lt_of_le_of_lt ?_ (lt_of_le_of_lt hlint_le
        ENNReal.ofReal_lt_top)⟩
      refine lintegral_mono fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal (hℓ_nonneg z)]
    refine ⟨hint_P, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_P (Eventually.of_forall hℓ_nonneg)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (integral_nonneg hℓ_nonneg) _)
        (mul_nonneg hLip.nonneg hη)) r)).1 hlint_le

/-- **Automatic `L^r` / `L^1` integrability on `wassersteinBall`**: if `ψ` is weakly
`(L, d)`-Lipschitz at `Set.range Z_data` and `r = 1 ∨ ∀ z, 0 ≤ ψ z`, then `fun z ↦ ψ z ^ r` is
Bochner integrable under every `P ∈ wassersteinBall d r (finiteProbMeasure Z_data μ) δ`. -/
theorem integrable_rpow_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    {P : ProbabilityMeasure Z}
    (hP : P ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) :
    Integrable (fun z ↦ ψ z ^ r) P.toMeasure := by
  obtain ⟨π, hπ, hcost⟩ :=
    exists_isCoupling_lintegral_lt_of_mem_wassersteinBall hr hδ hP zero_lt_one
  exact (integrable_and_integral_le_of_isCoupling Z_data hμ hd hr (by linarith) hψ_meas hψ_sign
    hLip hπ hcost.le).1

/-- For every `P ∈ wassersteinBall d r (finiteProbMeasure Z_data μ) δ`, the extended expectation
`erealExpect P.toMeasure (fun z ↦ ψ z ^ r)` agrees with the Bochner integral cast to `EReal`. -/
theorem erealExpect_rpow_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    {P : ProbabilityMeasure Z}
    (hP : P ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) :
    erealExpect P.toMeasure (fun z ↦ ψ z ^ r) =
      ((∫ z, ψ z ^ r ∂P.toMeasure : ℝ) : EReal) :=
  erealExpect_of_integrable
    (integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ hψ_meas hψ_sign hLip hP)

/-- Pointwise regularization upper bound on `∫ z, ψ z ^ r ∂P.toMeasure` for any single distribution
`P ∈ wassersteinBall d r (finiteProbMeasure Z_data μ) δ`. -/
theorem integral_rpow_le_wdroRegBound_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    {P : ProbabilityMeasure Z}
    (hP : P ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) :
    ∫ z, ψ z ^ r ∂P.toMeasure ≤
      wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ (fun z ↦ ψ z ^ r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ z, ψ z ^ r ∂P.toMeasure ≤
        ((∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) +
          L * (δ + ε)) ^ r := fun ε hε ↦ by
    obtain ⟨π, hπ, hcost⟩ :=
      exists_isCoupling_lintegral_lt_of_mem_wassersteinBall hr hδ hP hε
    exact (integrable_and_integral_le_of_isCoupling Z_data hμ hd hr (by linarith) hψ_meas
      hψ_sign hLip hπ hcost.le).2
  let a : ℝ := (∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r)
  have hcont : Continuous fun t : ℝ ↦ (a + L * (δ + t)) ^ r :=
    (Real.continuous_rpow_const hr0).comp (by fun_prop)
  have htend : Tendsto (fun n : ℕ ↦ (a + L * (δ + 1 / ((n : ℝ) + 1))) ^ r)
      atTop (nhds ((a + L * (δ + 0)) ^ r)) :=
    (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ge_of_tendsto' htend fun n ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
  simpa [wdroRegBound_def, a] using hlim

/-- Under `IsWeakLipschitzAt d (Set.range Z_data) L ψ`, the set of expectations
`∫ z, ψ z ^ r ∂P.toMeasure` over `wassersteinBall d r (finiteProbMeasure Z_data μ) δ` is bounded
above and the ball is nonempty. -/
theorem bddAbove_integral_rpow_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ) :
    BddAbove
      ((fun P : ProbabilityMeasure Z ↦ ∫ z, ψ z ^ r ∂P.toMeasure) ''
        wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) ∧
      (wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ).Nonempty := by
  refine ⟨⟨wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ (fun z ↦ ψ z ^ r), ?_⟩,
    ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact integral_rpow_le_wdroRegBound_of_mem_wassersteinBall Z_data hμ hd hr hδ hψ_meas
      hψ_sign hLip hP
  · exact nonempty_wassersteinBall hd hr
      ⟨MeasureTheory.finiteProbMeasure Z_data μ,
        MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩ δ

/-- Under `IsWeakLipschitzAt d (Set.range Z_data) L ψ`, the `EReal`-valued `wdroWorstCase` and
real-valued `wdroWorstCaseReal` coincide via coercion. -/
theorem wdroWorstCase_eq_coe_wdroWorstCaseReal {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ) :
    wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
      (wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ
        (fun z ↦ ψ z ^ r) : EReal) := by
  obtain ⟨hbdd, hne⟩ :=
    bddAbove_integral_rpow_wassersteinBall Z_data hμ hd hr hδ hψ_meas hψ_sign hLip
  exact wdroWorstCase_eq_coe_wdroWorstCaseReal_of_bddAbove hne
    (fun P hP ↦ integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ hψ_meas hψ_sign hLip hP)
    hbdd

/-! #### Weak duality bound `𝒮 ≤ ℐ` (Appendix A.1) -/

/-- **Weak duality upper bound `𝒮 ≤ ℐ`**: for any measurable loss `ℓ : Z → ℝ`, cost function `d`,
exponent `1 ≤ r`, radius `0 ≤ δ`, and empirical measure `finiteProbMeasure Z_data μ`, the primal
worst-case expected loss is bounded above by `wdroDualBound`. -/
theorem wdroWorstCase_le_wdroDualBound {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ)
    {ℓ : Z → ℝ} (hℓ : Measurable ℓ) :
    wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ ℓ ≤
      wdroDualBound Z_data μ d r δ ℓ := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have _ : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [wdroWorstCase_def, wdroDualBound_def]
  refine iSup₂_le fun P hP ↦ le_iInf₂ fun ρ hρ ↦ ?_
  let Φ : Z → EReal := fun z ↦
    ⨆ z' : Z, (ℓ z' : EReal) - ((ENNReal.ofReal ρ * d z' z ^ r : ℝ≥0∞) : EReal)
  have hΦ_ge : ∀ z : Z, (ℓ z : EReal) ≤ Φ z := fun z ↦ by
    have h0 : ENNReal.ofReal ρ * d z z ^ r = 0 := by
      rw [hd.self_eq_zero z, ENNReal.zero_rpow_of_pos hr0, mul_zero]
    calc
      (ℓ z : EReal) = (ℓ z : EReal) - ((ENNReal.ofReal ρ * d z z ^ r : ℝ≥0∞) : EReal) := by
        rw [h0, EReal.coe_ennreal_zero, sub_zero]
      _ ≤ Φ z := le_iSup (fun z' : Z ↦
        (ℓ z' : EReal) - ((ENNReal.ofReal ρ * d z' z ^ r : ℝ≥0∞) : EReal)) z
  have hΦ_ne_bot : ∀ z : Z, Φ z ≠ ⊥ := fun z ↦
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hΦ_ge z)
  by_cases htop_exists : ∃ i : Fin N, μ i ≠ 0 ∧ Φ (Z_data i) = ⊤
  · obtain ⟨i₀, hμi₀, hΦi₀⟩ := htop_exists
    have hμpos : 0 < μ i₀ := lt_of_le_of_ne (hμ.nonneg i₀) (Ne.symm hμi₀)
    have hsum_top : ∑ i : Fin N, (μ i : EReal) * Φ (Z_data i) = ⊤ := by
      classical
      have hterm_top : (μ i₀ : EReal) * Φ (Z_data i₀) = ⊤ := by
        rw [hΦi₀, EReal.coe_mul_top_of_pos hμpos]
      have hrest_ne_bot : (∑ i ∈ Finset.univ.erase i₀, (μ i : EReal) * Φ (Z_data i)) ≠ ⊥ := by
        refine ne_of_gt ?_
        have hle : (∑ i ∈ Finset.univ.erase i₀, (μ i : EReal) * (ℓ (Z_data i) : EReal)) ≤
            ∑ i ∈ Finset.univ.erase i₀, (μ i : EReal) * Φ (Z_data i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hΦ_ge _) (EReal.coe_nonneg.2 (hμ.nonneg i))
        have hreal : (∑ i ∈ Finset.univ.erase i₀, (μ i : EReal) * (ℓ (Z_data i) : EReal)) =
            ((∑ i ∈ Finset.univ.erase i₀, μ i * ℓ (Z_data i) : ℝ) : EReal) := by
          rw [EReal.coe_finsetSum]
          exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_mul _ _).symm
        rw [hreal] at hle
        exact (EReal.bot_lt_coe _).trans_le hle
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hterm_top,
        EReal.top_add_of_ne_bot hrest_ne_bot]
    change erealExpect P.toMeasure ℓ ≤
      ((ρ * δ ^ r : ℝ) : EReal) + ∑ i : Fin N, (μ i : EReal) * Φ (Z_data i)
    rw [hsum_top, EReal.coe_add_top]; exact le_top
  · push Not at htop_exists
    by_cases hneg_top : (∫⁻ z, ENNReal.ofReal (-ℓ z) ∂P.toMeasure) = ⊤
    · rw [erealExpect_def, hneg_top, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
    · let A_pos : Set Z := ⋃ (i : Fin N) (_ : μ i ≠ 0), {Z_data i}
      have hA_meas : MeasurableSet A_pos :=
        MeasurableSet.iUnion fun i ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_singleton (Z_data i)
      classical
      let F_img : Finset Z := Finset.univ.image Z_data
      let C_meas : Z → ℝ := fun z ↦
        ∑ x ∈ F_img, Set.indicator ({x} ∩ A_pos) (fun _ ↦ (Φ x).toReal) z
      have hC_meas : Measurable C_meas :=
        Finset.measurable_sum F_img fun x _ ↦
          measurable_const.indicator ((measurableSet_singleton x).inter hA_meas)
      have hC_eq_of_mem : ∀ z ∈ A_pos, C_meas z = (Φ z).toReal := fun z hz ↦ by
        have hzF : z ∈ F_img := by
          simp only [A_pos, Set.mem_iUnion, Set.mem_singleton_iff] at hz
          obtain ⟨i, _, rfl⟩ := hz
          exact Finset.mem_image_of_mem Z_data (Finset.mem_univ i)
        dsimp only [C_meas]
        rw [Finset.sum_eq_single z]
        · simp [hz]
        · intro x _ hxz; simp [Set.indicator_of_notMem, hxz.symm]
        · intro hnot; exact absurd hzF hnot
      have hsum_eq : ∑ i : Fin N, (μ i : EReal) * Φ (Z_data i) =
          ((∑ i : Fin N, μ i * C_meas (Z_data i) : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hμi : μ i = 0
        · simp [hμi]
        · have hzA : Z_data i ∈ A_pos :=
            Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hμi, rfl⟩⟩
          rw [hC_eq_of_mem (Z_data i) hzA, EReal.coe_mul,
            EReal.coe_toReal (htop_exists i hμi) (hΦ_ne_bot _)]
      change erealExpect P.toMeasure ℓ ≤
        ((ρ * δ ^ r : ℝ) : EReal) + ∑ i : Fin N, (μ i : EReal) * Φ (Z_data i)
      rw [hsum_eq, ← EReal.coe_add]
      have hstep : ∀ ε : ℝ, 0 < ε →
          ∃ _ : Integrable ℓ P.toMeasure,
            ∫ z, ℓ z ∂P.toMeasure ≤
              ρ * ((δ + ε) ^ r) + ∑ i : Fin N, μ i * C_meas (Z_data i) := fun ε hε ↦ by
        obtain ⟨π, hπ, hcost⟩ :=
          exists_isCoupling_lintegral_lt_of_mem_wassersteinBall hr hδ hP hε
        have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        have hae_A : ∀ᵐ p ∂π, p.2 ∈ A_pos := by
          refine mem_ae_iff.2 ?_
          have hcompl : {p : Z × Z | p.2 ∈ A_pos}ᶜ = Set.univ ×ˢ A_posᶜ := by ext ⟨_, _⟩; simp
          rw [hcompl, hπ.measure_univ_prod hA_meas.compl,
            MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hμi : μ i = 0
          · simp [hμi]
          · have hzA : Z_data i ∈ A_pos :=
              Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hμi, rfl⟩⟩
            simp [hzA]
        have hd_meas : Measurable fun p : Z × Z ↦ ENNReal.ofReal ρ * d p.1 p.2 ^ r :=
          (hd.measurable.pow_const r).const_mul _
        have hd_le : ∫⁻ p, ENNReal.ofReal ρ * d p.1 p.2 ^ r ∂π ≤
            ENNReal.ofReal (ρ * (δ + ε) ^ r) := by
          rw [lintegral_const_mul _ (hd.measurable.pow_const r), ENNReal.ofReal_mul hρ]; gcongr
        have hd_lt : ∫⁻ p, ENNReal.ofReal ρ * d p.1 p.2 ^ r ∂π < ⊤ :=
          lt_of_le_of_lt hd_le ENNReal.ofReal_lt_top
        have hae_fin : ∀ᵐ p ∂π, ENNReal.ofReal ρ * d p.1 p.2 ^ r < ⊤ :=
          ae_lt_top hd_meas hd_lt.ne
        have hae_real : ∀ᵐ p ∂π,
            ℓ p.1 ≤ C_meas p.2 + (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal := by
          filter_upwards [hae_A, hae_fin] with p hpA hpfin
          obtain ⟨i, hμi_mem⟩ := Set.mem_iUnion.1 hpA
          obtain ⟨hμi, hi_eq⟩ := Set.mem_iUnion.1 hμi_mem
          have hpz : p.2 = Z_data i := Set.mem_singleton_iff.1 hi_eq
          have hΦ_top : Φ p.2 ≠ ⊤ := hpz ▸ htop_exists i hμi
          have hsub_le : (ℓ p.1 : EReal) -
              ((ENNReal.ofReal ρ * d p.1 p.2 ^ r : ℝ≥0∞) : EReal) ≤ (C_meas p.2 : EReal) := by
            rw [hC_eq_of_mem p.2 hpA, EReal.coe_toReal hΦ_top (hΦ_ne_bot p.2)]
            exact le_iSup (fun z' : Z ↦
              (ℓ z' : EReal) - ((ENNReal.ofReal ρ * d z' p.2 ^ r : ℝ≥0∞) : EReal)) p.1
          have hadd_le : (ℓ p.1 : EReal) ≤
              (C_meas p.2 : EReal) + ((ENNReal.ofReal ρ * d p.1 p.2 ^ r : ℝ≥0∞) : EReal) :=
            (EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _))
              (.inr (EReal.coe_ne_bot _))).1 hsub_le
          rwa [← EReal.coe_ennreal_toReal hpfin.ne, ← EReal.coe_add, EReal.coe_le_coe_iff]
            at hadd_le
        have hC_int : Integrable (fun p : Z × Z ↦ C_meas p.2) π :=
          hπ.integrable_comp_snd (MeasureTheory.integrable_finiteProbMeasure Z_data μ C_meas)
        have hd_int : Integrable (fun p : Z × Z ↦ (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal) π :=
          integrable_toReal_of_lintegral_ne_top hd_meas.aemeasurable hd_lt.ne
        have hU_int : Integrable
            (fun p : Z × Z ↦ C_meas p.2 + (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal) π :=
          hC_int.add hd_int
        have hpos_lt : ∫⁻ z, ENNReal.ofReal (ℓ z) ∂P.toMeasure < ⊤ := by
          rw [← hπ.lintegral_comp_fst hℓ.ennreal_ofReal.aemeasurable]
          refine lt_of_le_of_lt (lintegral_mono_ae (hae_real.mono fun p hp ↦
            (ENNReal.ofReal_le_ofReal hp).trans ?_)) hU_int.2
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        have hℓ_int : Integrable ℓ P.toMeasure := by
          refine ⟨hℓ.aestronglyMeasurable, ?_⟩
          have hsum_lt : (∫⁻ z, ENNReal.ofReal (ℓ z) ∂P.toMeasure) +
              (∫⁻ z, ENNReal.ofReal (-ℓ z) ∂P.toMeasure) < ⊤ :=
            ENNReal.add_lt_top.2 ⟨hpos_lt, Ne.lt_top hneg_top⟩
          rw [← lintegral_add_left hℓ.ennreal_ofReal] at hsum_lt
          refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hsum_lt
          rw [Real.eNorm_eq_ofReal_abs]
          rcases le_total 0 (ℓ z) with hz | hz
          · simp [abs_of_nonneg hz]
          · simp [abs_of_nonpos hz]
        refine ⟨hℓ_int, ?_⟩
        have hℓ1_int : Integrable (fun p : Z × Z ↦ ℓ p.1) π := hπ.integrable_comp_fst hℓ_int
        have hd_real_le : ∫ p, (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal ∂π ≤
            ρ * (δ + ε) ^ r := by
          rw [integral_toReal hd_meas.aemeasurable hae_fin]
          exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hρ (Real.rpow_nonneg (by linarith) r))
            hd_le
        calc
          ∫ z, ℓ z ∂P.toMeasure = ∫ p, ℓ p.1 ∂π :=
            (hπ.integral_comp_fst hℓ.aestronglyMeasurable).symm
          _ ≤ ∫ p, (C_meas p.2 + (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal) ∂π :=
            integral_mono_ae hℓ1_int hU_int hae_real
          _ = ∫ p, C_meas p.2 ∂π + ∫ p, (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal ∂π :=
            integral_add hC_int hd_int
          _ = ∑ i : Fin N, μ i * C_meas (Z_data i) +
                ∫ p, (ENNReal.ofReal ρ * d p.1 p.2 ^ r).toReal ∂π := by
            rw [hπ.integral_comp_snd hC_meas.aestronglyMeasurable,
              MeasureTheory.integral_finiteProbMeasure Z_data hμ.nonneg C_meas]
            simp [smul_eq_mul]
          _ ≤ ρ * (δ + ε) ^ r + ∑ i : Fin N, μ i * C_meas (Z_data i) := by linarith
      obtain ⟨hℓ_int, _⟩ := hstep 1 zero_lt_one
      rw [erealExpect_of_integrable hℓ_int, EReal.coe_le_coe_iff]
      let S_sum : ℝ := ∑ i : Fin N, μ i * C_meas (Z_data i)
      have hcont : Continuous fun t : ℝ ↦ ρ * (δ + t) ^ r + S_sum :=
        ((continuous_const.mul ((Real.continuous_rpow_const hr0.le).comp
          (continuous_const.add continuous_id))).add continuous_const)
      have htend : Tendsto (fun n : ℕ ↦ ρ * (δ + 1 / ((n : ℝ) + 1)) ^ r + S_sum)
          atTop (nhds (ρ * (δ + 0) ^ r + S_sum)) :=
        (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := ge_of_tendsto' htend fun n ↦ (hstep (1 / ((n : ℝ) + 1)) (by positivity)).2
      simpa [S_sum] using hlim

/-! #### Lower, upper, zero-slope, and zero-radius bounds (Theorem 3.1) -/

private lemma ereal_iSup_add_iSup_le {α β : Sort*} (u : α → EReal) (v : β → EReal) :
    (⨆ x, u x) + (⨆ y, v y) ≤ ⨆ x, ⨆ y, (u x + v y) := by
  refine EReal.add_le_of_forall_lt fun a' ha' b' hb' ↦ ?_
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 ha'
  obtain ⟨y, hy⟩ := lt_iSup_iff.1 hb'
  exact (add_le_add hx.le hy.le).trans
    ((le_iSup (fun y' ↦ u x + v y') y).trans (le_iSup (fun x' ↦ ⨆ y', u x' + v y') x))

private lemma ereal_coe_mul_iSup_of_nonneg {α : Type*} [Nonempty α] {c : ℝ} (hc : 0 ≤ c)
    (u : α → EReal) : (c : EReal) * (⨆ x, u x) = ⨆ x, (c : EReal) * u x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_antisymm ?_
      (iSup_le fun x ↦ mul_le_mul_of_nonneg_left (le_iSup u x) (EReal.coe_nonneg.2 hc))
    set M := ⨆ x, (c : EReal) * u x
    have hle : ∀ x, u x ≤ ((c⁻¹ : ℝ) : EReal) * M := fun x ↦ by
      have h2 := mul_le_mul_of_nonneg_left (le_iSup (fun y ↦ (c : EReal) * u y) x)
        (EReal.coe_nonneg.2 (inv_pos.2 hc_pos).le)
      rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc_pos.ne', EReal.coe_one, one_mul] at h2
    have hmul := mul_le_mul_of_nonneg_left (iSup_le hle) (EReal.coe_nonneg.2 hc)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc_pos.ne', EReal.coe_one, one_mul] at hmul

/-- **Empirical lower bound `E_{P_N}[ℓ(Z)] ≤ ℒ`**: under `IsWeightVec μ`, `IsCostFunction d`, and
`1 ≤ r`, the empirical expectation is bounded above by the weighted singleton lower bound
`wdroLowerBound`. -/
theorem erealExpect_le_wdroLowerBound {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) (δ : ℝ) (ℓ : Z → ℝ) :
    erealExpect (MeasureTheory.finiteProbMeasure Z_data μ) ℓ ≤
      wdroLowerBound Z_data μ d r δ ℓ := by
  rw [erealExpect_finiteProbMeasure Z_data hμ.nonneg ℓ, EReal.coe_finsetSum, wdroLowerBound_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EReal.coe_mul]
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (hμ.nonneg i))
  let P_dirac : ProbabilityMeasure Z := ⟨Measure.dirac (Z_data i), inferInstance⟩
  have hmem : P_dirac ∈ wassersteinBall d r (Measure.dirac (Z_data i)) δ :=
    self_mem_wassersteinBall hd hr P_dirac δ
  rw [wdroSingletonWorstCase_def, wdroWorstCase_def]
  calc
    (ℓ (Z_data i) : EReal) = erealExpect P_dirac.toMeasure ℓ := by simp [P_dirac]
    _ ≤ ⨆ P ∈ wassersteinBall d r (Measure.dirac (Z_data i)) δ, erealExpect P.toMeasure ℓ :=
        le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) P_dirac hmem

/-- **Weighted singleton lower bound `ℒ ≤ 𝒮`**: under `IsWeightVec μ`, `IsCostFunction d`, `1 ≤ r`,
and `0 ≤ δ`, `wdroLowerBound` bounds `wdroWorstCase` from below. -/
theorem wdroLowerBound_le_wdroWorstCase {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : Z → ℝ) :
    wdroLowerBound Z_data μ d r δ ℓ ≤
      wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ ℓ := by
  let B : Fin N → Type _ := fun i ↦
    {P : ProbabilityMeasure Z //
      P ∈ wassersteinBall d r (Measure.dirac (Z_data i)) δ ∧ ⊥ < erealExpect P.toMeasure ℓ}
  have hB_ne : ∀ i : Fin N, Nonempty (B i) := fun i ↦ by
    let P_dirac : ProbabilityMeasure Z := ⟨Measure.dirac (Z_data i), inferInstance⟩
    exact ⟨⟨P_dirac, self_mem_wassersteinBall hd hr P_dirac δ, by simp [P_dirac]⟩⟩
  have hsup_eq : ∀ i : Fin N,
      wdroSingletonWorstCase d r (Z_data i) δ ℓ =
        ⨆ q : B i, erealExpect q.1.toMeasure ℓ := fun i ↦ by
    rw [wdroSingletonWorstCase_def, wdroWorstCase_def]
    refine le_antisymm ?_
      (iSup_le fun q ↦ le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) q.1 q.2.1)
    refine iSup₂_le fun P hP ↦ ?_
    by_cases hbot : ⊥ < erealExpect P.toMeasure ℓ
    · exact le_iSup (fun q : B i ↦ erealExpect q.1.toMeasure ℓ) ⟨P, hP, hbot⟩
    · rw [eq_bot_iff.2 (not_lt.1 hbot)]; exact bot_le
  classical
  have hsum_le : ∀ s : Finset (Fin N),
      ∑ i ∈ s, (μ i : EReal) * (⨆ q : B i, erealExpect q.1.toMeasure ℓ) ≤
        ⨆ (choice : ∀ i : Fin N, B i),
          ∑ i ∈ s, (μ i : EReal) * erealExpect (choice i).1.toMeasure ℓ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have : Nonempty (∀ i : Fin N, B i) := ⟨fun i ↦ (hB_ne i).some⟩; simp
    | @insert i₀ s hi₀ ih =>
      have : Nonempty (B i₀) := hB_ne i₀
      rw [Finset.sum_insert hi₀, ereal_coe_mul_iSup_of_nonneg (hμ.nonneg i₀)]
      refine (add_le_add le_rfl ih).trans ((ereal_iSup_add_iSup_le _ _).trans ?_)
      refine iSup_le fun q₀ ↦ iSup_le fun choice ↦ ?_
      let choice' : ∀ i : Fin N, B i := Function.update choice i₀ q₀
      refine le_trans ?_ (le_iSup
        (fun c : ∀ i : Fin N, B i ↦
          ∑ i ∈ insert i₀ s, (μ i : EReal) * erealExpect (c i).1.toMeasure ℓ) choice')
      rw [Finset.sum_insert hi₀]
      have hhead : choice' i₀ = q₀ := Function.update_self i₀ q₀ choice
      have htail : ∑ i ∈ s, (μ i : EReal) * erealExpect (choice' i).1.toMeasure ℓ =
          ∑ i ∈ s, (μ i : EReal) * erealExpect (choice i).1.toMeasure ℓ :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
          simp [choice', Function.update_of_ne hne]
      rw [hhead, htail]
  rw [wdroLowerBound_def]
  simp_rw [hsup_eq]
  refine (hsum_le Finset.univ).trans (iSup_le fun choice ↦ ?_)
  let P_fam : Fin N → ProbabilityMeasure Z := fun i ↦ (choice i).1
  have hmix_mem : mixtureProbMeasure hμ P_fam ∈
      wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ :=
    sum_smul_mem_wassersteinBall_finiteProbMeasure Z_data hμ hd.measurable hr hδ P_fam
      fun i ↦ (choice i).2.1
  have hmix_exp : erealExpect (mixtureProbMeasure hμ P_fam).toMeasure ℓ =
      ∑ i : Fin N, (μ i : EReal) * erealExpect (choice i).1.toMeasure ℓ :=
    erealExpect_sum_smul (fun i ↦ (choice i).1.toMeasure) hμ.nonneg fun i _ ↦ (choice i).2.2
  rw [← hmix_exp, wdroWorstCase_def]
  exact le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) (mixtureProbMeasure hμ P_fam) hmix_mem

/-- **Regularization upper bound `𝒮 ≤ 𝒰` (`EReal` form)**: if `ψ` is weakly `(L, d)`-Lipschitz at
`Set.range Z_data` and `r = 1 ∨ ∀ z, 0 ≤ ψ z`, then `wdroWorstCase` of `ℓ z = ψ z ^ r` is bounded
above by `(wdroRegBound P_N r L δ ℓ : EReal)`. -/
theorem wdroWorstCase_le_wdroRegBound {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ)
    {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ) (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z)
    (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ) :
    wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) ≤
      (wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ
        (fun z ↦ ψ z ^ r) : EReal) := by
  rw [wdroWorstCase_def]
  refine iSup₂_le fun P hP ↦ ?_
  rw [erealExpect_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ hψ_meas hψ_sign hLip hP,
    EReal.coe_le_coe_iff]
  exact integral_rpow_le_wdroRegBound_of_mem_wassersteinBall Z_data hμ hd hr hδ hψ_meas hψ_sign
    hLip hP

/-- **Regularization upper bound `𝒮 ≤ 𝒰` (`ℝ` form)**: if `ψ` is weakly `(L, d)`-Lipschitz at
`Set.range Z_data` and `r = 1 ∨ ∀ z, 0 ≤ ψ z`, then `wdroWorstCaseReal` of `ℓ z = ψ z ^ r` is
bounded above by `wdroRegBound P_N r L δ ℓ`. -/
theorem wdroWorstCaseReal_le_wdroRegBound {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ) :
    wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) ≤
      wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ (fun z ↦ ψ z ^ r) := by
  rw [← EReal.coe_le_coe_iff,
    ← wdroWorstCase_eq_coe_wdroWorstCaseReal Z_data hμ hd hr hδ hψ_meas hψ_sign hLip]
  exact wdroWorstCase_le_wdroRegBound Z_data hμ hd hr hδ hψ_meas hψ_sign hLip

/-- **Zero weak-Lipschitz constant equality (`EReal` form)**: if `ψ` is weakly `(0, d)`-Lipschitz
at `Set.range Z_data`, then `wdroWorstCase` of `ℓ z = ψ z ^ r` equals the empirical expectation
`erealExpect P_N ℓ`. -/
theorem wdroWorstCase_eq_of_isWeakLipschitzAt_zero {Z : Type*} [MeasurableSpace Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) (δ : ℝ) {ψ : Z → ℝ} (hLip : IsWeakLipschitzAt d (Set.range Z_data) 0 ψ) :
    wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
      erealExpect (MeasureTheory.finiteProbMeasure Z_data μ) (fun z ↦ ψ z ^ r) := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let i₀ : Fin N := hμ.nonempty.some
  have hconst : (fun z ↦ ψ z ^ r) = fun _ ↦ ψ (Z_data i₀) ^ r := funext fun z ↦ by
    rw [eq_const_of_isWeakLipschitzAt_zero ⟨Z_data i₀, Set.mem_range_self i₀⟩ hLip z (Z_data i₀)]
  obtain ⟨P₀, hP₀⟩ := nonempty_wassersteinBall hd hr ⟨P_N, hPN_prob⟩ δ
  rw [hconst, erealExpect_const P_N, wdroWorstCase_def]
  refine le_antisymm (iSup₂_le fun P _ ↦ by rw [erealExpect_const]) ?_
  calc
    ((ψ (Z_data i₀) ^ r : ℝ) : EReal) =
        erealExpect P₀.toMeasure (fun _ ↦ ψ (Z_data i₀) ^ r) := by rw [erealExpect_const]
    _ ≤ ⨆ P ∈ wassersteinBall d r P_N δ, erealExpect P.toMeasure (fun _ ↦ ψ (Z_data i₀) ^ r) :=
      le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure (fun _ ↦ ψ (Z_data i₀) ^ r)) P₀ hP₀

/-- **Zero weak-Lipschitz constant equality (`ℝ` form)**: if `ψ` is weakly `(0, d)`-Lipschitz at
`Set.range Z_data`, then `wdroWorstCaseReal` of `ℓ z = ψ z ^ r` equals `∫ z, ψ z ^ r ∂P_N`. -/
theorem wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero {Z : Type*} [MeasurableSpace Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) (δ : ℝ) {ψ : Z → ℝ} (hLip : IsWeakLipschitzAt d (Set.range Z_data) 0 ψ) :
    wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
      ∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let i₀ : Fin N := hμ.nonempty.some
  have hconst : (fun z ↦ ψ z ^ r) = fun _ ↦ ψ (Z_data i₀) ^ r := funext fun z ↦ by
    rw [eq_const_of_isWeakLipschitzAt_zero ⟨Z_data i₀, Set.mem_range_self i₀⟩ hLip z (Z_data i₀)]
  obtain ⟨P₀, hP₀⟩ := nonempty_wassersteinBall hd hr ⟨P_N, hPN_prob⟩ δ
  rw [hconst, wdroWorstCaseReal_def, integral_const, probReal_univ, one_smul]
  have himg : ((fun P : ProbabilityMeasure Z ↦ ∫ _, ψ (Z_data i₀) ^ r ∂P.toMeasure) ''
      wassersteinBall d r P_N δ) = {ψ (Z_data i₀) ^ r} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff, integral_const, probReal_univ, one_smul]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨P₀, hP₀, hy.symm⟩⟩
  rw [himg, csSup_singleton]

/-- **Zero-radius coincidence (`δ = 0`)**: if `ψ` is weakly `(L, d)`-Lipschitz at
`Set.range Z_data` and `r = 1 ∨ ∀ z, 0 ≤ ψ z`, then at `δ = 0` all four quantities
`wdroWorstCase`, `wdroLowerBound`, `wdroRegBound`, and the empirical expectation coincide. -/
theorem wdroWorstCase_zero_radius {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) {L : ℝ} {ψ : Z → ℝ}
    (hψ_meas : Measurable ψ) (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z)
    (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z ↦ ψ z ^ r
    wdroWorstCase d r P_N 0 ℓ = erealExpect P_N ℓ ∧
      wdroLowerBound Z_data μ d r 0 ℓ = erealExpect P_N ℓ ∧
      (wdroRegBound P_N r L 0 ℓ : EReal) = erealExpect P_N ℓ ∧
      wdroWorstCaseReal d r P_N 0 ℓ = ∫ z, ℓ z ∂P_N := by
  dsimp only
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  let ℓ := fun z ↦ ψ z ^ r
  have hℓ_sign : r = 1 ∨ ∀ z, 0 ≤ ℓ z := hψ_sign.imp id fun h z ↦ Real.rpow_nonneg (h z) r
  have hreg : (wdroRegBound P_N r L 0 ℓ : EReal) = erealExpect P_N ℓ := by
    rw [wdroRegBound_zero_radius P_N hr L hℓ_sign,
      erealExpect_of_integrable (MeasureTheory.integrable_finiteProbMeasure Z_data μ ℓ)]
  have hlow1 : erealExpect P_N ℓ ≤ wdroLowerBound Z_data μ d r 0 ℓ :=
    erealExpect_le_wdroLowerBound Z_data hμ hd hr 0 ℓ
  have hlow2 : wdroLowerBound Z_data μ d r 0 ℓ ≤ wdroWorstCase d r P_N 0 ℓ :=
    wdroLowerBound_le_wdroWorstCase Z_data hμ hd hr le_rfl ℓ
  have hupp : wdroWorstCase d r P_N 0 ℓ ≤ erealExpect P_N ℓ :=
    (wdroWorstCase_le_wdroRegBound Z_data hμ hd hr le_rfl hψ_meas hψ_sign hLip).trans_eq hreg
  have hS : wdroWorstCase d r P_N 0 ℓ = erealExpect P_N ℓ := le_antisymm hupp (hlow1.trans hlow2)
  have hL : wdroLowerBound Z_data μ d r 0 ℓ = erealExpect P_N ℓ :=
    le_antisymm (hlow2.trans hupp) hlow1
  have hR : wdroWorstCaseReal d r P_N 0 ℓ = ∫ z, ℓ z ∂P_N := by
    apply EReal.coe_injective
    rw [← wdroWorstCase_eq_coe_wdroWorstCaseReal Z_data hμ hd hr le_rfl hψ_meas hψ_sign hLip, hS,
      erealExpect_of_integrable (MeasureTheory.integrable_finiteProbMeasure Z_data μ ℓ)]
  exact ⟨hS, hL, hreg, hR⟩

end BoundsAndMainTheorem

end Papers.arxiv_2402_03942
