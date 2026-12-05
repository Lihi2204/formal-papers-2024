module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.HilbertOperator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^p$ Characterization of the Hilbert-Type Operator $H_\beta$

Continuation of `Papers.arxiv_2401_02507.HilbertOperator` completing Section 2.2
(`thm:q1`, `thm:qlarge`, and `thm:main2`) of Jean-Marcel Tanoh Dje, Felix Ofori, and
Benoît F. Sehba, *Boundedness of the Bergman projection on some weighted mixed norm Lebesgue
spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`, ll. 199–208 and 314–389).

## Main declarations

* `hilbertOp_bounded_of_one_lt`:
  sufficiency in `thm:qlarge` ($1 < p < \infty$, $\alpha + 1 < p(\beta + 1)$) via Schur's test.
* `hilbertOp_bounded_iff_of_eq_one` (`thm:q1`), `hilbertOp_bounded_iff_of_one_lt` (`thm:qlarge`),
  and `hilbertOp_bounded_iff` (`thm:main2`):
  necessary and sufficient condition $\alpha + 1 < p(\beta + 1)$ for $1 \le p < \infty$.
* `hilbertOpCLM_of_lt`:
  realization of $H_\beta$ as a continuous $\mathbb{C}$-linear operator on
  $L^p((0, \infty), \omega^k(y) y^\alpha\, dy)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 1 (`ll. 199–208`): `\label{thm:main2}`.
* Section 2.2 (`ll. 316–389`): `\label{thm:q1}`, `\label{thm:qlarge}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section MainTheorems

/-- Sufficiency in **Theorem (`thm:qlarge`)** (`ll. 358–378`): for $1 < p < \infty$,
$\alpha, \beta > -1$, and $\alpha + 1 < p(\beta + 1)$, $H_\beta$ is bounded on
$L^p((0, \infty), \omega^k(y) y^\alpha\, dy)$ via Schur's test. -/
theorem hilbertOp_bounded_of_one_lt {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 < p) (hparam : α + 1 < p * (β + 1))
    (ε : Bool × Bool) (k : ℝ) :
    IsHilbertOpBounded Φ ε k α β p := by
  let q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpq1 : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have h1β : 0 < 1 + β := by linarith [hβ]
  have hα₁ : 0 < (α + 1) / p := div_pos (by linarith) hp0
  have hβ₁ : -1 < β - (α + 1) / p := by
    have h1 : (α + 1) / p < β + 1 := (div_lt_iff₀ hp0).mpr (by linarith [h1β])
    linarith
  have hq_inv : (α + 1) / q = α + 1 - (α + 1) / p := by
    have h1 : 1 / q = 1 - 1 / p := by linarith
    calc (α + 1) / q = (α + 1) * (1 / q) := div_eq_mul_one_div _ _
      _ = (α + 1) * (1 - 1 / p) := by rw [h1]
      _ = α + 1 - (α + 1) / p := by ring
  have hβ₂ : -1 < α - (α + 1) / q := by
    have h2 : 0 < (α + 1) / p := hα₁
    linarith
  have hα₂ : 0 < β - α + (α + 1) / q := by
    have h2 : (α + 1) / p < β + 1 := (div_lt_iff₀ hp0).mpr (by linarith)
    linarith
  obtain ⟨C₁, hC₁, hfr1⟩ := exists_pos_integral_rpow_div_add_rpow_Ioi hα₁ hβ₁
  obtain ⟨_, C₂, _, hC₂, hfr2⟩ := integral_weightOmega_rpow_forelliRudin_Ioi_equiv hΦ hα₂ hβ₂ ε k
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le (by assumption) hC₂
  let C : ℝ := C₁ ^ (1 / q) * C₂ ^ (1 / p)
  have hCpos : 0 < C := mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hC₂pos _)
  let μ : Measure ℝ := lineWeightMeasure Φ ε k α
  have hσ : SigmaFinite μ := sigmaFinite_lineWeightMeasure hΦ.isGrowthFunction ε k α
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    (Set.Ioi (0 : ℝ)).indicator (lineWeightDensity Φ ε (-k) (β - α)) y *
      ENNReal.ofReal ((x + y) ^ (-(1 + β)))
  let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-(α + 1) / (p * q)))
  have hK_meas : Measurable (Function.uncurry K) :=
    ((measurable_indicator_lineWeightDensity hΦ.isGrowthFunction ε (-k) (β - α)).comp
      measurable_snd).mul
      (ENNReal.measurable_ofReal.comp
        ((measurable_fst.add measurable_snd).pow_const (-(1 + β))))
  have hφ_meas : Measurable φ :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(α + 1) / (p * q)))
  have hφ0 : ∀ᵐ x ∂μ, φ x ≠ 0 := by
    filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α] with x hx
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hx) _)).ne'
  have hφtop : ∀ᵐ x ∂μ, φ x ≠ ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hschur1 : ∀ᵐ x ∂μ, ∫⁻ y, K x y * φ y ^ q ∂μ ≤ ENNReal.ofReal C₁ * φ x ^ q := by
    filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α] with x hx
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [lintegral_lineWeightMeasure hΦ.isGrowthFunction]
    have hcongr : ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * (K x y * φ y ^ q) =
        ENNReal.ofReal (∫ y in Set.Ioi 0, y ^ (β - (α + 1) / p) / (x + y) ^ (1 + β)) := by
      have hint1 := integrableOn_rpow_div_add_rpow_Ioi hα₁ hβ₁ hxpos
      have hint1' : IntegrableOn
          (fun y : ℝ ↦ y ^ (β - (α + 1) / p) / (x + y) ^ (1 + β)) (Set.Ioi 0) := by
        refine hint1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
        have hexp : 1 + (α + 1) / p + (β - (α + 1) / p) = 1 + β := by ring
        rw [hexp]
      rw [ofReal_integral_eq_lintegral_ofReal hint1'
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦
          div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le _)
            (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hy]) _)))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hypos : 0 < y := Set.mem_Ioi.mp hy
      have hwpos : 0 < weightOmega Φ ε y := weightOmega_pos Φ ε y
      have hφyq : φ y ^ q = ENNReal.ofReal (y ^ (-(α + 1) / p)) := by
        dsimp only [φ]
        calc (ENNReal.ofReal (y ^ (-(α + 1) / (p * q)))) ^ q
            = ENNReal.ofReal ((y ^ (-(α + 1) / (p * q))) ^ q) :=
              ENNReal.ofReal_rpow_of_nonneg (x := y ^ (-(α + 1) / (p * q)))
                (Real.rpow_nonneg hypos.le _) hq0.le
          _ = ENNReal.ofReal (y ^ (-(α + 1) / p)) := by
              rw [← Real.rpow_mul hypos.le, show -(α + 1) / (p * q) * q = -(α + 1) / p by
                field_simp [hq0.ne']]
      simp only [K, hy, Set.indicator_of_mem, lineWeightDensity_apply, hφyq]
      have hxy : 0 < x + y := add_pos hxpos hypos
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hw1 : (weightOmega Φ ε y) ^ k * (weightOmega Φ ε y) ^ (-k) = 1 := by
        rw [← Real.rpow_add hwpos, add_neg_cancel, Real.rpow_zero]
      have hy1 : y ^ α * y ^ (β - α) * y ^ (-(α + 1) / p) = y ^ (β - (α + 1) / p) := by
        rw [← Real.rpow_add hypos, ← Real.rpow_add hypos]; congr 1; ring
      rw [Real.rpow_neg hxy.le, ← div_eq_mul_inv]
      calc (weightOmega Φ ε y) ^ k * y ^ α *
            ((weightOmega Φ ε y) ^ (-k) * y ^ (β - α) * ((x + y) ^ (1 + β))⁻¹ *
              y ^ (-(α + 1) / p))
          = ((weightOmega Φ ε y) ^ k * (weightOmega Φ ε y) ^ (-k)) *
              (y ^ α * y ^ (β - α) * y ^ (-(α + 1) / p)) / (x + y) ^ (1 + β) := by ring
        _ = y ^ (β - (α + 1) / p) / (x + y) ^ (1 + β) := by rw [hw1, one_mul, hy1]
    have hφxq : φ x ^ q = ENNReal.ofReal (x ^ (-(α + 1) / p)) := by
      dsimp only [φ]
      calc (ENNReal.ofReal (x ^ (-(α + 1) / (p * q)))) ^ q
          = ENNReal.ofReal ((x ^ (-(α + 1) / (p * q))) ^ q) :=
            ENNReal.ofReal_rpow_of_nonneg (x := x ^ (-(α + 1) / (p * q)))
              (Real.rpow_nonneg hxpos.le _) hq0.le
        _ = ENNReal.ofReal (x ^ (-(α + 1) / p)) := by
            rw [← Real.rpow_mul hxpos.le, show -(α + 1) / (p * q) * q = -(α + 1) / p by
              field_simp [hq0.ne']]
    rw [hcongr, hφxq, ← ENNReal.ofReal_mul hC₁.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have heq1 := hfr1 x hxpos
    have hexp : 1 + (α + 1) / p + (β - (α + 1) / p) = 1 + β := by ring
    rw [hexp] at heq1; rw [neg_div]; exact heq1
  have hschur2 : ∀ᵐ y ∂μ, ∫⁻ x, K x y * φ x ^ p ∂μ ≤ ENNReal.ofReal C₂ * φ y ^ p := by
    filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hwpos : 0 < weightOmega Φ ε y := weightOmega_pos Φ ε y
    rw [lintegral_lineWeightMeasure hΦ.isGrowthFunction]
    have hcongr : ∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x * (K x y * φ x ^ p) =
        ENNReal.ofReal ((weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
          ∫ x in Set.Ioi 0, (weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) /
            (x + y) ^ (1 + β)) := by
      have hint2 := integrableOn_weightOmega_rpow_forelliRudin_Ioi hΦ hα₂ hβ₂ ε k hypos
      have hint2' : IntegrableOn (fun x : ℝ ↦
          (weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) / (x + y) ^ (1 + β)) (Set.Ioi 0) := by
        refine hint2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
        dsimp only
        have hexp : 1 + (β - α + (α + 1) / q) + (α - (α + 1) / q) = 1 + β := by ring
        rw [hexp, add_comm y x]
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint2'.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hwpos.le (-k))
            (Real.rpow_nonneg hypos.le (β - α)))
            (div_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k)
              (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _))
              (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _))))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hxpos : 0 < x := Set.mem_Ioi.mp hx
      have hxy : 0 < x + y := add_pos hxpos hypos
      have hφxp : φ x ^ p = ENNReal.ofReal (x ^ (-(α + 1) / q)) := by
        dsimp only [φ]
        calc (ENNReal.ofReal (x ^ (-(α + 1) / (p * q)))) ^ p
            = ENNReal.ofReal ((x ^ (-(α + 1) / (p * q))) ^ p) :=
              ENNReal.ofReal_rpow_of_nonneg (x := x ^ (-(α + 1) / (p * q)))
                (Real.rpow_nonneg hxpos.le _) hp0.le
          _ = ENNReal.ofReal (x ^ (-(α + 1) / q)) := by
              rw [← Real.rpow_mul hxpos.le, show -(α + 1) / (p * q) * p = -(α + 1) / q by
                field_simp [hp0.ne']]
      simp only [K, hy, Set.indicator_of_mem, lineWeightDensity_apply, hφxp]
      have hA : 0 ≤ (weightOmega Φ ε x) ^ k * x ^ α :=
        mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le _) (Real.rpow_nonneg hxpos.le _)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hA]
      congr 1
      have hx1 : x ^ α * x ^ (-(α + 1) / q) = x ^ (α - (α + 1) / q) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      rw [Real.rpow_neg hxy.le, ← div_eq_mul_inv]
      calc (weightOmega Φ ε x) ^ k * x ^ α *
            ((weightOmega Φ ε y) ^ (-k) * y ^ (β - α) * ((x + y) ^ (1 + β))⁻¹ *
              x ^ (-(α + 1) / q))
          = (weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
              ((weightOmega Φ ε x) ^ k * (x ^ α * x ^ (-(α + 1) / q)) / (x + y) ^ (1 + β)) := by
            ring
        _ = (weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
              ((weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) / (x + y) ^ (1 + β)) := by
            rw [hx1]
    have hφyp : φ y ^ p = ENNReal.ofReal (y ^ (-(α + 1) / q)) := by
      dsimp only [φ]
      calc (ENNReal.ofReal (y ^ (-(α + 1) / (p * q)))) ^ p
          = ENNReal.ofReal ((y ^ (-(α + 1) / (p * q))) ^ p) :=
            ENNReal.ofReal_rpow_of_nonneg (x := y ^ (-(α + 1) / (p * q)))
              (Real.rpow_nonneg hypos.le _) hp0.le
        _ = ENNReal.ofReal (y ^ (-(α + 1) / q)) := by
            rw [← Real.rpow_mul hypos.le, show -(α + 1) / (p * q) * p = -(α + 1) / q by
              field_simp [hp0.ne']]
    rw [hcongr, hφyp, ← ENNReal.ofReal_mul hC₂pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfr2_y := (hfr2 y hypos).2
    have hexp : 1 + (β - α + (α + 1) / q) + (α - (α + 1) / q) = 1 + β := by ring
    have hrew : ∫ x in Set.Ioi 0,
          (weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) / (x + y) ^ (1 + β) =
        ∫ x in Set.Ioi 0,
          (weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) /
            (y + x) ^ (1 + (β - α + (α + 1) / q) + (α - (α + 1) / q)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [hexp, add_comm y x]
    rw [hrew]
    calc (weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
          ∫ x in Set.Ioi 0,
            (weightOmega Φ ε x) ^ k * x ^ (α - (α + 1) / q) /
              (y + x) ^ (1 + (β - α + (α + 1) / q) + (α - (α + 1) / q))
        ≤ (weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
            (C₂ * ((weightOmega Φ ε y) ^ k * y ^ (-(β - α + (α + 1) / q)))) :=
          mul_le_mul_of_nonneg_left hfr2_y
            (mul_nonneg (Real.rpow_nonneg hwpos.le (-k)) (Real.rpow_nonneg hypos.le (β - α)))
      _ = C₂ * y ^ (-(α + 1) / q) := by
          have hw1 : (weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k = 1 := by
            rw [← Real.rpow_add hwpos, neg_add_cancel, Real.rpow_zero]
          have hy1 : y ^ (β - α) * y ^ (-(β - α + (α + 1) / q)) = y ^ (-(α + 1) / q) := by
            rw [← Real.rpow_add hypos]; congr 1; ring
          calc (weightOmega Φ ε y) ^ (-k) * y ^ (β - α) *
                (C₂ * ((weightOmega Φ ε y) ^ k * y ^ (-(β - α + (α + 1) / q))))
              = C₂ * ((weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k) *
                  (y ^ (β - α) * y ^ (-(β - α + (α + 1) / q))) := by ring
            _ = C₂ * y ^ (-(α + 1) / q) := by rw [hw1, mul_one, hy1]
  refine isHilbertOpBounded_of_lintegral_bound hΦ.isGrowthFunction ε k α β p C hp0 hCpos fun f ↦ ?_
  have hschur := schur_lintegral_bound hpq hK_meas hφ_meas hφ0 hφtop
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hschur1 hschur2
    (Lp.stronglyMeasurable f).eNorm.aemeasurable
  have hlhs : (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
        (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p) ^ (1 / p) =
      (∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μ) ^ p ∂μ) ^ (1 / p) := by
    rw [lintegral_lineWeightMeasure hΦ.isGrowthFunction]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    congr 2; rw [hilbertOpENNReal_def]; dsimp only [μ]
    rw [lintegral_lineWeightMeasure hΦ.isGrowthFunction]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hwpos : 0 < weightOmega Φ ε y := weightOmega_pos Φ ε y
    have hxy : 0 < x + y := add_pos (Set.mem_Ioi.mp hx) hypos
    simp only [K, hy, Set.indicator_of_mem, lineWeightDensity_apply]
    have hA : 0 ≤ (weightOmega Φ ε y) ^ k * y ^ α :=
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hypos.le _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
    congr 2
    have hw1 : (weightOmega Φ ε y) ^ k * (weightOmega Φ ε y) ^ (-k) = 1 := by
      rw [← Real.rpow_add hwpos, add_neg_cancel, Real.rpow_zero]
    have hy1 : y ^ α * y ^ (β - α) = y ^ β := by
      rw [← Real.rpow_add hypos, add_sub_cancel]
    rw [Real.rpow_neg hxy.le, ← div_eq_mul_inv]
    calc y ^ β / (x + y) ^ (1 + β)
        = (1 * y ^ β) / (x + y) ^ (1 + β) := by rw [one_mul]
      _ = ((weightOmega Φ ε y) ^ k * (weightOmega Φ ε y) ^ (-k) *
            (y ^ α * y ^ (β - α))) * ((x + y) ^ (1 + β))⁻¹ := by rw [hw1, hy1, div_eq_mul_inv]
      _ = (weightOmega Φ ε y) ^ k * y ^ α *
            ((weightOmega Φ ε y) ^ (-k) * y ^ (β - α) / (x + y) ^ (1 + β)) := by ring
  have hrhs : (ENNReal.ofReal C₁) ^ (1 / q) * (ENNReal.ofReal C₂) ^ (1 / p) *
        (∫⁻ y, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) =
      ENNReal.ofReal C * eLpNorm (⇑f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := by
    rw [eLpNorm_lineWeightMeasure_eq hΦ.isGrowthFunction ε k α hp0 (Lp.aestronglyMeasurable f),
      lintegral_lineWeightMeasure hΦ.isGrowthFunction]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (x := C₁) hC₁.le hpq.symm.one_div_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (x := C₂) hC₂pos.le hpq.one_div_nonneg,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₁.le _)]
  exact hlhs ▸ hschur.trans_eq hrhs

private lemma param_lt_of_isHilbertOpBounded {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 0 < p) (ε : Bool × Bool) (k : ℝ)
    (hbd : IsHilbertOpBounded Φ ε k α β p) :
    α + 1 < p * (β + 1) := by
  by_contra hnot; rw [not_lt] at hnot
  obtain ⟨C, hC, hbound⟩ := hbd
  have hioi2_weighted :
      IntegrableOn (fun x : ℝ ↦ (weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β))) (Set.Ioi 2) := by
    let f₀ : ℝ → ℂ := (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ))
    have hf₀_mem : MemLp f₀ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := by
      rw [memLp_lineWeightMeasure_iff hΦ.isGrowthFunction ε k α hp]
      refine ⟨(stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
      have hcont : ContinuousOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) (Set.Icc 1 2) :=
        (((continuousOn_weightOmega hΦ.isGrowthFunction ε).rpow_const fun _ _ ↦
          Or.inl (weightOmega_pos Φ ε _).ne').mul (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (Set.mem_Ioi.mp hy).ne')).mono fun _ hy ↦ zero_lt_one.trans_le hy.1
      have hint_icc : IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) (Set.Icc 1 2) :=
        hcont.integrableOn_Icc
      rw [← integrableOn_Ici_iff_integrableOn_Ioi]
      refine (hint_icc.integrable_indicator measurableSet_Icc).integrableOn.congr_fun
        (fun y _ ↦ ?_) measurableSet_Ici
      by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
      · simp [f₀, hy, Real.one_rpow p]
      · simp [f₀, hy, Real.zero_rpow hp.ne']
    let f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := hf₀_mem.toLp f₀
    have hfae : (⇑f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] f₀ :=
      (lineWeightMeasure_ae_eq_iff hΦ.isGrowthFunction ε k α).mp hf₀_mem.coeFn_toLp
    have hhop_eq : hilbertOp β f = hilbertOp β f₀ := hilbertOp_congr_ae β hfae
    let c₀ : ℝ := min 1 ((2 : ℝ) ^ β) * (2 : ℝ) ^ (-(1 + β))
    have hc₀ : 0 < c₀ := mul_pos
      (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two β))
      (Real.rpow_pos_of_pos zero_lt_two _)
    have hhop_lo : ∀ x ∈ Set.Ioi (2 : ℝ), c₀ * x ^ (-(1 + β)) ≤ ‖hilbertOp β f x‖ := by
      intro x hx; have hx2 : 2 < x := Set.mem_Ioi.mp hx
      rw [hhop_eq, hilbertOp_def]
      have hint_real : IntegrableOn (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + β)) (Set.Icc 1 2) := by
        refine ContinuousOn.integrableOn_Icc ?_
        refine (continuousOn_id.rpow_const fun y hy ↦
            Or.inl (zero_lt_one.trans_le (Set.mem_Icc.mp hy).1).ne').div
          ((continuousOn_const.add continuousOn_id).rpow_const fun y hy ↦
            Or.inl (ne_of_gt (show 0 < x + y by linarith [(Set.mem_Icc.mp hy).1])))
          fun y hy ↦ (Real.rpow_pos_of_pos
            (show 0 < x + y by linarith [(Set.mem_Icc.mp hy).1]) _).ne'
      have heq_int : ∫ y in Set.Ioi 0, f₀ y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) =
          ((∫ y in Set.Icc 1 2, y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) := by
        have hcongr : ∫ y in Set.Ioi 0, f₀ y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) =
            ∫ y in Set.Ioi 0,
              (((Set.Icc 1 2).indicator (fun y ↦ y ^ β / (x + y) ^ (1 + β)) y : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          by_cases hy : y ∈ Set.Icc (1 : ℝ) 2 <;> simp [f₀, hy]
        rw [hcongr, integral_complex_ofReal, setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_right.mpr fun _ hy ↦ zero_lt_one.trans_le (Set.mem_Icc.mp hy).1]
      rw [heq_int, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
        fun y hy ↦ div_nonneg (Real.rpow_nonneg (zero_le_one.trans (Set.mem_Icc.mp hy).1) β)
          (Real.rpow_nonneg (by linarith [(Set.mem_Icc.mp hy).1]) _))]
      have hconst := setIntegral_ge_of_const_le_real measurableSet_Icc
        (by simp [Real.volume_Icc]) (c := c₀ * x ^ (-(1 + β))) (fun y hy ↦ ?_) hint_real
      · rw [show volume.real (Set.Icc (1 : ℝ) 2) = 1 by
          rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num, mul_one] at hconst
        exact hconst
      · have hy1 : 1 ≤ y := hy.1; have hy2 : y ≤ 2 := hy.2
        have hnum : min 1 ((2 : ℝ) ^ β) ≤ y ^ β := by
          rcases le_or_gt 0 β with hβ0 | hβ0
          · exact (min_le_left _ _).trans ((Real.one_rpow β).symm.trans_le
              (Real.rpow_le_rpow zero_le_one hy1 hβ0))
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy1) hy2 hβ0.le)
        have hden : (x + y) ^ (1 + β) ≤ (2 : ℝ) ^ (1 + β) * x ^ (1 + β) := by
          rw [← Real.mul_rpow zero_le_two (by linarith)]
          exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        calc c₀ * x ^ (-(1 + β))
            = min 1 ((2 : ℝ) ^ β) / ((2 : ℝ) ^ (1 + β) * x ^ (1 + β)) := by
              dsimp [c₀]; rw [div_eq_mul_inv, mul_inv,
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by linarith : 0 ≤ x)]
              ring
          _ ≤ y ^ β / (x + y) ^ (1 + β) := by gcongr
    have hhop_mem : MemLp (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
      memLp_hilbertOp_of_bounded ε k α β p hbound f
    rw [memLp_lineWeightMeasure_iff hΦ.isGrowthFunction ε k α hp] at hhop_mem
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ (weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β)))
        (volume.restrict (Set.Ioi 2)) :=
      (((((continuousOn_weightOmega hΦ.isGrowthFunction ε).rpow_const fun _ _ ↦
          Or.inl (weightOmega_pos Φ ε _).ne').mul (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (Set.mem_Ioi.mp hy).ne')).mono
          fun _ hx ↦ zero_lt_two.trans hx).aestronglyMeasurable measurableSet_Ioi).mul
        ((continuousOn_id.rpow_const fun _ hx ↦
          Or.inl (zero_lt_two.trans hx).ne').aestronglyMeasurable measurableSet_Ioi)
        |>.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ by
          have hxpos : 0 < x := zero_lt_two.trans hx
          dsimp only [Pi.mul_apply, id_eq]
          rw [mul_assoc, ← Real.rpow_add hxpos, show α + (-p * (1 + β)) = α - p * (1 + β) by ring]))
    refine (hhop_mem.2.mono_set (Set.Ioi_subset_Ioi zero_le_two)).const_mul
      ((c₀ ^ p)⁻¹) |>.mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hxpos : 0 < x := zero_lt_two.trans hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k)
      (Real.rpow_nonneg hxpos.le _))]
    have hxp : (c₀ * x ^ (-(1 + β))) ^ p ≤ ‖hilbertOp β f x‖ ^ p :=
      Real.rpow_le_rpow (mul_nonneg hc₀.le (Real.rpow_nonneg hxpos.le _)) (hhop_lo x hx) hp.le
    rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hxpos.le _), ← Real.rpow_mul hxpos.le] at hxp
    have hprod : c₀ ^ p * ((weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β))) ≤
        ‖hilbertOp β f x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α) := by
      have heq : c₀ ^ p * ((weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β))) =
          (c₀ ^ p * x ^ (-(1 + β) * p)) * ((weightOmega Φ ε x) ^ k * x ^ α) := by
        have hxpow : x ^ (α - p * (1 + β)) = x ^ (-(1 + β) * p) * x ^ α := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        rw [hxpow]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hxp
        (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k) (Real.rpow_nonneg hxpos.le α))
    calc (weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β))
        = (c₀ ^ p)⁻¹ * (c₀ ^ p * ((weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β)))) := by
          field_simp [(Real.rpow_pos_of_pos hc₀ p).ne']
      _ ≤ (c₀ ^ p)⁻¹ * (‖hilbertOp β f x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α)) := by gcongr
  by_cases hcase1 : 0 ≤ k ∨ p * (β + 1) < α + 1
  · rcases hcase1 with hk0 | hstrict
    · have hint_ioi2 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi 2) := by
        refine hioi2_weighted.mono'
          ((continuousOn_id.rpow_const fun _ hx ↦
            Or.inl (zero_lt_two.trans (Set.mem_Ioi.mp hx)).ne').aestronglyMeasurable
            measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
        have hx2 : 2 < x := Set.mem_Ioi.mp hx
        have hxpos : 0 < x := zero_lt_two.trans hx2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
        have hw1 : 1 ≤ (weightOmega Φ ε x) ^ k :=
          Real.one_le_rpow (one_le_weightOmega Φ ε x) hk0
        have hrpow_le : x ^ (-1 : ℝ) ≤ x ^ (α - p * (1 + β)) :=
          Real.rpow_le_rpow_of_exponent_le (hx := (by linarith : (1 : ℝ) ≤ x)) (by linarith)
        calc x ^ (-1 : ℝ) = 1 * x ^ (-1 : ℝ) := (one_mul _).symm
          _ ≤ (weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β)) := by gcongr
      exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_rfl : (-1 : ℝ) ≤ -1) hint_ioi2
    · have hk0 : k < 0 := not_le.mp fun h ↦
        not_integrableOn_Ioi_rpow_of_neg_one_le (le_rfl : (-1 : ℝ) ≤ -1) (by
          refine hioi2_weighted.mono'
            ((continuousOn_id.rpow_const fun _ hx ↦
              Or.inl (zero_lt_two.trans (Set.mem_Ioi.mp hx)).ne').aestronglyMeasurable
              measurableSet_Ioi)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
          have hx2 : 2 < x := Set.mem_Ioi.mp hx
          have hxpos : 0 < x := zero_lt_two.trans hx2
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
          calc x ^ (-1 : ℝ) = 1 * x ^ (-1 : ℝ) := (one_mul _).symm
            _ ≤ (weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β)) :=
              mul_le_mul (Real.one_le_rpow (one_le_weightOmega Φ ε x) h)
                (Real.rpow_le_rpow_of_exponent_le (hx := (by linarith : (1 : ℝ) ≤ x)) (by linarith))
                (Real.rpow_nonneg hxpos.le _)
                (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k))
      let δ : ℝ := α + 1 - p * (β + 1)
      have hδ : 0 < δ := sub_pos.mpr hstrict
      let η : ℝ := min 1 (δ / (-k))
      have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (neg_pos.mpr hk0))
      have hη_le1 : η ≤ 1 := min_le_left _ _
      have hkη : (-k) * η ≤ δ := by
        have h := mul_le_mul_of_nonneg_left (min_le_right 1 (δ / (-k))) (neg_pos.mpr hk0).le
        rwa [mul_div_cancel₀ _ (neg_pos.mpr hk0).ne'] at h
      obtain ⟨Cu, hCu1, p₀, hp₀1, hupper⟩ := hΦ.exists_upper_bound
      let B : ℝ := 2 + max (Real.log (Φ 1)) 0 + max (Real.log (Cu * Φ 1)) 0 + p₀ * η⁻¹
      have hB1 : 1 ≤ B := by
        have := le_max_right (Real.log (Φ 1)) 0
        have := le_max_right (Real.log (Cu * Φ 1)) 0
        have : 0 ≤ p₀ * η⁻¹ := by positivity
        linarith
      have hBpos : 0 < B := zero_lt_one.trans_le hB1
      have hω_upper : ∀ {x : ℝ}, 2 < x → weightOmega Φ ε x ≤ B * x ^ η := by
        intro x hx2
        have hxpos : 0 < x := zero_lt_two.trans hx2
        have hx1 : 1 ≤ x := by linarith
        have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx1 hη_pos.le
        have hlog_x : Real.log x ≤ η⁻¹ * x ^ η := by
          have h1 : η * Real.log x = Real.log (x ^ η) := (Real.log_rpow hxpos η).symm
          have h2 : Real.log (x ^ η) ≤ x ^ η :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos η)).trans (by linarith)
          calc Real.log x = η⁻¹ * (η * Real.log x) := by field_simp [hη_pos.ne']
            _ ≤ η⁻¹ * x ^ η := mul_le_mul_of_nonneg_left (h1 ▸ h2) (inv_nonneg.mpr hη_pos.le)
        have h1 : max (Real.log (Φ x⁻¹)) 0 ≤ max (Real.log (Φ 1)) 0 :=
          max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hxpos))
            (hΦ.isGrowthFunction.monotoneOn (inv_pos.mpr hxpos).le zero_le_one
              (inv_le_one_of_one_le₀ hx1)))
        have hΦx : Φ x ≤ Cu * Φ 1 * x ^ p₀ := by
          have h := hupper 1 zero_lt_one x hx1
          rw [one_mul] at h; exact h.trans_eq (by ring)
        have h2 : max (Real.log (Φ x)) 0 ≤ max (Real.log (Cu * Φ 1)) 0 + p₀ * Real.log x := by
          have hlog_Φx : Real.log (Φ x) ≤ Real.log (Cu * Φ 1) + p₀ * Real.log x := by
            calc Real.log (Φ x) ≤ Real.log (Cu * Φ 1 * x ^ p₀) :=
                  Real.log_le_log (hΦ.pos hxpos) hΦx
              _ = Real.log (Cu * Φ 1) + Real.log (x ^ p₀) :=
                  Real.log_mul (mul_pos (by linarith) (hΦ.pos zero_lt_one)).ne'
                    (Real.rpow_pos_of_pos hxpos p₀).ne'
              _ = Real.log (Cu * Φ 1) + p₀ * Real.log x := by rw [Real.log_rpow hxpos]
          exact max_le (hlog_Φx.trans (add_le_add_left (le_max_left _ _) _))
            (add_nonneg (le_max_right _ _) (mul_nonneg (by linarith) (Real.log_nonneg hx1)))
        have hsum : weightOmega Φ ε x ≤
            2 + max (Real.log (Φ 1)) 0 + max (Real.log (Cu * Φ 1)) 0 + p₀ * Real.log x := by
          rcases ε with ⟨_ | _, _ | _⟩ <;>
            simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
            linarith [le_max_right (Real.log (Φ 1)) 0, le_max_right (Real.log (Cu * Φ 1)) 0,
              mul_nonneg (by linarith : 0 ≤ p₀) (Real.log_nonneg hx1)]
        calc weightOmega Φ ε x
            ≤ (2 + max (Real.log (Φ 1)) 0 + max (Real.log (Cu * Φ 1)) 0) * 1 +
                p₀ * (η⁻¹ * x ^ η) := by
              rw [mul_one]
              exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog_x (by linarith)) _)
          _ ≤ (2 + max (Real.log (Φ 1)) 0 + max (Real.log (Cu * Φ 1)) 0) * x ^ η +
                (p₀ * η⁻¹) * x ^ η := by
              have hnn : 0 ≤ 2 + max (Real.log (Φ 1)) 0 + max (Real.log (Cu * Φ 1)) 0 := by
                have := le_max_right (Real.log (Φ 1)) 0
                have := le_max_right (Real.log (Cu * Φ 1)) 0; linarith
              rw [mul_assoc p₀]
              exact add_le_add_left (mul_le_mul_of_nonneg_left hxη hnn) _
          _ = B * x ^ η := by dsimp [B]; ring
      have hint_ioi2 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi 2) := by
        refine (hioi2_weighted.const_mul (B ^ (-k))).mono'
          ((continuousOn_id.rpow_const fun _ hx ↦
            Or.inl (zero_lt_two.trans (Set.mem_Ioi.mp hx)).ne').aestronglyMeasurable
            measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
        have hx2 : 2 < x := Set.mem_Ioi.mp hx
        have hxpos : 0 < x := zero_lt_two.trans hx2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
        have hw_lo : B ^ k * x ^ (-δ) ≤ (weightOmega Φ ε x) ^ k := by
          have h1 : (weightOmega Φ ε x) ^ (-k) ≤ B ^ (-k) * x ^ δ := by
            calc (weightOmega Φ ε x) ^ (-k)
                ≤ (B * x ^ η) ^ (-k) :=
                  Real.rpow_le_rpow (weightOmega_pos Φ ε x).le (hω_upper hx) (neg_pos.mpr hk0).le
              _ = B ^ (-k) * (x ^ η) ^ (-k) :=
                  Real.mul_rpow hBpos.le (Real.rpow_nonneg hxpos.le η)
              _ = B ^ (-k) * x ^ ((-k) * η) := by rw [← Real.rpow_mul hxpos.le, mul_comm η]
              _ ≤ B ^ (-k) * x ^ δ := by
                  gcongr
                  linarith
          have h2 := inv_anti₀ (Real.rpow_pos_of_pos (weightOmega_pos Φ ε x) (-k)) h1
          rwa [mul_inv, ← Real.rpow_neg (weightOmega_pos Φ ε x).le, neg_neg,
            ← Real.rpow_neg hBpos.le, neg_neg, ← Real.rpow_neg hxpos.le] at h2
        calc x ^ (-1 : ℝ) = B ^ (-k) * (B ^ k * x ^ (-δ) * x ^ (α - p * (1 + β))) := by
              have hB1 : B ^ (-k) * B ^ k = 1 := by
                rw [← Real.rpow_add hBpos, neg_add_cancel, Real.rpow_zero]
              have hx1 : x ^ (-δ) * x ^ (α - p * (1 + β)) = x ^ (-1 : ℝ) := by
                rw [← Real.rpow_add hxpos]; congr 1; dsimp [δ]; ring
              calc x ^ (-1 : ℝ) = 1 * x ^ (-1 : ℝ) := (one_mul _).symm
                _ = (B ^ (-k) * B ^ k) * (x ^ (-δ) * x ^ (α - p * (1 + β))) := by rw [hB1, hx1]
                _ = B ^ (-k) * (B ^ k * x ^ (-δ) * x ^ (α - p * (1 + β))) := by ring
          _ ≤ B ^ (-k) * ((weightOmega Φ ε x) ^ k * x ^ (α - p * (1 + β))) := by gcongr
      exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_rfl : (-1 : ℝ) ≤ -1) hint_ioi2
  · push Not at hcase1
    obtain ⟨hk0, heq_le⟩ := hcase1
    have heq : p * (β + 1) = α + 1 := le_antisymm hnot heq_le
    let M : ℝ := 1 + max (Real.log (Φ 1)) 0
    have hM1 : 1 ≤ M := by linarith [le_max_right (Real.log (Φ 1)) 0]
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    have hω_comp : ∀ {r x : ℝ}, 0 < r → r < x → x < 1 →
        weightOmega Φ ε x ≤ M * weightOmega Φ ε r := by
      intro r x hr hrx hx1
      have hxpos : 0 < x := hr.trans hrx
      have h1 : max (Real.log (Φ x⁻¹)) 0 ≤ max (Real.log (Φ r⁻¹)) 0 :=
        max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hxpos))
          (hΦ.isGrowthFunction.monotoneOn (inv_pos.mpr hxpos).le (inv_pos.mpr hr).le
            (inv_anti₀ hr hrx.le)))
      have h2 : max (Real.log (Φ x)) 0 ≤ max (Real.log (Φ 1)) 0 :=
        max_le_max_right 0 (Real.log_le_log (hΦ.pos hxpos)
          (hΦ.isGrowthFunction.monotoneOn hxpos.le zero_le_one hx1.le))
      have hadd : weightOmega Φ ε x ≤ weightOmega Φ ε r + max (Real.log (Φ 1)) 0 := by
        rcases ε with ⟨_ | _, _ | _⟩ <;>
          simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
          linarith [le_max_right (Real.log (Φ r)) 0, le_max_right (Real.log (Φ r⁻¹)) 0,
            le_max_right (Real.log (Φ 1)) 0]
      calc weightOmega Φ ε x ≤ weightOmega Φ ε r + max (Real.log (Φ 1)) 0 := hadd
        _ ≤ weightOmega Φ ε r + max (Real.log (Φ 1)) 0 * weightOmega Φ ε r := by
            gcongr; exact le_mul_of_one_le_right (le_max_right _ _) (one_le_weightOmega Φ ε r)
        _ = M * weightOmega Φ ε r := by dsimp [M]; ring
    obtain ⟨_, c_up, _, hc_up, hioo_eq⟩ := integral_weightOmega_rpow_mul_rpow_Ioo_equiv hΦ hα ε k
    have hc_up_pos : 0 < c_up := lt_of_lt_of_le (by assumption) hc_up
    let c_lo : ℝ := M ^ k * (2 ^ (-(1 + β)) / (1 + β)) ^ p
    have hc_lo_pos : 0 < c_lo := mul_pos (Real.rpow_pos_of_pos hMpos k)
      (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith)) p)
    have hlog_bound : ∀ {r : ℝ}, 0 < r → r < 1 → c_lo * Real.log (1 / r) ≤ C ^ p * c_up := by
      intro r hr hr1
      let f_r : ℝ → ℂ := (Set.Ioo 0 r).indicator (fun _ ↦ (1 : ℂ))
      have hfr_mem : MemLp f_r (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := by
        rw [memLp_lineWeightMeasure_iff hΦ.isGrowthFunction ε k α hp]
        refine ⟨(stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable, ?_⟩
        have hint_ioo := integrableOn_weightOmega_rpow_mul_rpow_Ioo hΦ hα ε k hr
        refine (hint_ioo.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun
          (fun y _ ↦ ?_) measurableSet_Ioi
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) r
        · simp [f_r, hy, Real.one_rpow p]
        · simp [f_r, hy, Real.zero_rpow hp.ne']
      let F_r : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := hfr_mem.toLp f_r
      have hFae : (⇑F_r : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] f_r :=
        (lineWeightMeasure_ae_eq_iff hΦ.isGrowthFunction ε k α).mp hfr_mem.coeFn_toLp
      have hhop_eq : hilbertOp β F_r = hilbertOp β f_r := hilbertOp_congr_ae β hFae
      let a₀ : ℝ := 2 ^ (-(1 + β)) / (1 + β)
      have ha₀ : 0 < a₀ := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith)
      have hhop_lo : ∀ x ∈ Set.Ioo r 1,
          a₀ * r ^ (1 + β) * x ^ (-(1 + β)) ≤ ‖hilbertOp β F_r x‖ := by
        intro x hx; have hxpos : 0 < x := hr.trans hx.1
        rw [hhop_eq, hilbertOp_def]
        have hint_real : IntegrableOn (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + β)) (Set.Ioo 0 r) := by
          have hcont : ContinuousOn (fun y : ℝ ↦ y ^ β / (x + y) ^ (1 + β)) (Set.Ioo 0 r) :=
            (continuousOn_id.rpow_const fun y hy ↦ Or.inl (Set.mem_Ioo.mp hy).1.ne').div
              ((continuousOn_const.add continuousOn_id).rpow_const fun y hy ↦
                Or.inl (ne_of_gt (show 0 < x + y by linarith [hxpos, (Set.mem_Ioo.mp hy).1])))
              fun y hy ↦ (Real.rpow_pos_of_pos
                (show 0 < x + y by linarith [hxpos, (Set.mem_Ioo.mp hy).1]) _).ne'
          refine ((integrableOn_rpow_Ioo hβ hr).const_mul ((x ^ (1 + β))⁻¹)).mono'
            (hcont.aestronglyMeasurable measurableSet_Ioo)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy ↦ ?_))
          rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hy.1.le β)
            (Real.rpow_nonneg (by linarith [hy.1]) _)), inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.1.le β)
            (Real.rpow_pos_of_pos hxpos _)
            (Real.rpow_le_rpow hxpos.le (by linarith [hy.1]) (by linarith))
        have heq_int : ∫ y in Set.Ioi 0, f_r y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) =
            ((∫ y in Set.Ioo 0 r, y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) := by
          have hcongr : ∫ y in Set.Ioi 0, f_r y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) =
              ∫ y in Set.Ioi 0,
                (((Set.Ioo 0 r).indicator (fun y ↦ y ^ β / (x + y) ^ (1 + β)) y : ℝ) : ℂ) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
            by_cases hy : y ∈ Set.Ioo (0 : ℝ) r <;> simp [f_r, hy]
          rw [hcongr, integral_complex_ofReal, setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
        rw [heq_int, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo
          fun y hy ↦ div_nonneg (Real.rpow_nonneg hy.1.le β)
            (Real.rpow_nonneg (by linarith [hy.1]) _))]
        have hmono := setIntegral_mono_on ((integrableOn_rpow_Ioo hβ hr).const_mul
          (2 ^ (-(1 + β)) * x ^ (-(1 + β)))) hint_real measurableSet_Ioo fun y hy ↦ ?_
        · rw [integral_const_mul, integral_rpow_Ioo hβ hr] at hmono
          exact hmono.trans_eq' (by dsimp [a₀]; ring)
        · have hden : (x + y) ^ (1 + β) ≤ (2 : ℝ) ^ (1 + β) * x ^ (1 + β) := by
            rw [← Real.mul_rpow zero_le_two hxpos.le]
            exact Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hx.1, hy.2]) (by linarith)
          calc (2 : ℝ) ^ (-(1 + β)) * x ^ (-(1 + β)) * y ^ β
              = y ^ β / ((2 : ℝ) ^ (1 + β) * x ^ (1 + β)) := by
                rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_neg hxpos.le]; ring
            _ ≤ y ^ β / (x + y) ^ (1 + β) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hy.1.le β)
                  (Real.rpow_pos_of_pos (by linarith [hxpos, hy.1]) _) hden
      have hhop_mem : MemLp (hilbertOp β F_r) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
        memLp_hilbertOp_of_bounded ε k α β p hbound F_r
      have hhop_int : IntegrableOn (fun x : ℝ ↦
          ‖hilbertOp β F_r x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α)) (Set.Ioo r 1) :=
        ((memLp_lineWeightMeasure_iff hΦ.isGrowthFunction ε k α hp).mp hhop_mem).2.mono_set
          fun _ hx ↦ hr.trans hx.1
      have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo r 1) :=
        ((continuousOn_id.inv₀ fun y hy ↦
          (hr.trans_le (Set.mem_Icc.mp hy).1).ne').integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hlo_int : c_lo * (weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)) * Real.log (1 / r) ≤
          ∫ x in Set.Ioo r 1, ‖hilbertOp β F_r x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α) := by
        have hconst_int := hinv_int.const_mul (c_lo * (weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)))
        have hmono := setIntegral_mono_on hconst_int hhop_int measurableSet_Ioo fun x hx ↦ ?_
        · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hr1.le, integral_inv_of_pos hr zero_lt_one] at hmono
          exact hmono
        · have hxpos : 0 < x := hr.trans hx.1
          have hw_lo : M ^ k * (weightOmega Φ ε r) ^ k ≤ (weightOmega Φ ε x) ^ k :=
            (Real.rpow_le_rpow_of_nonpos (weightOmega_pos Φ ε x)
              (hω_comp hr hx.1 hx.2) hk0.le).trans_eq'
              (Real.mul_rpow hMpos.le (weightOmega_pos Φ ε r).le)
          have hxp : (a₀ * r ^ (1 + β) * x ^ (-(1 + β))) ^ p ≤ ‖hilbertOp β F_r x‖ ^ p :=
            Real.rpow_le_rpow (mul_nonneg (mul_nonneg ha₀.le (Real.rpow_nonneg hr.le (1 + β)))
              (Real.rpow_nonneg hxpos.le (-(1 + β)))) (hhop_lo x hx) hp.le
          rw [Real.mul_rpow (mul_nonneg ha₀.le (Real.rpow_nonneg hr.le _))
            (Real.rpow_nonneg hxpos.le _), Real.mul_rpow ha₀.le (Real.rpow_nonneg hr.le _),
            ← Real.rpow_mul hr.le, ← Real.rpow_mul hxpos.le] at hxp
          have hxinv : x⁻¹ = x ^ (α - p * (1 + β)) := by
            rw [← Real.rpow_neg_one x, show α - p * (1 + β) = -1 by linarith]
          calc c_lo * (weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)) * x⁻¹
              = (a₀ ^ p * r ^ ((1 + β) * p) * x ^ (-(1 + β) * p)) *
                  ((M ^ k * (weightOmega Φ ε r) ^ k) * x ^ α) := by
                have hc_eq : c_lo = M ^ k * a₀ ^ p := rfl
                rw [hxinv, hc_eq, mul_comm (1 + β) p, mul_assoc (a₀ ^ p * r ^ (p * (1 + β))),
                  mul_left_comm (x ^ (-(1 + β) * p)), ← Real.rpow_add hxpos]
                have hexp : -(1 + β) * p + α = α - p * (1 + β) := by ring
                rw [hexp]; ring
            _ ≤ ‖hilbertOp β F_r x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α) :=
                mul_le_mul hxp (mul_le_mul_of_nonneg_right hw_lo (Real.rpow_nonneg hxpos.le α))
                  (mul_nonneg (mul_nonneg (Real.rpow_nonneg hMpos.le k)
                    (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k)) (Real.rpow_nonneg hxpos.le α))
                  (Real.rpow_nonneg (norm_nonneg _) p)
      have hup_norm : eLpNorm (hilbertOp β F_r) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ^ p ≤
          ENNReal.ofReal (C ^ p * c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α))) := by
        have hF_norm : eLpNorm F_r (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ^ p ≤
            ENNReal.ofReal (c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α))) := by
          rw [eLpNorm_congr_ae hfr_mem.coeFn_toLp,
            eLpNorm_lineWeightMeasure_eq hΦ.isGrowthFunction ε k α hp hfr_mem.aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
          have hint_ioo := integrableOn_weightOmega_rpow_mul_rpow_Ioo hΦ hα ε k hr
          have heq_set : ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f_r y‖ₑ ^ p =
              ∫⁻ y in Set.Ioo 0 r, lineWeightDensity Φ ε k α y := by
            rw [← lintegral_indicator measurableSet_Ioo (lineWeightDensity Φ ε k α),
              ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Set.Ioo (0 : ℝ) r
            · have hy0 : y ∈ Set.Ioi (0 : ℝ) := hy.1
              simp [f_r, hy, hy0, ENNReal.one_rpow]
            · simp [f_r, hy, hp]
          rw [heq_set]
          simp only [lineWeightDensity_apply]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy ↦
              mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k)
                (Real.rpow_nonneg hy.1.le α)))]
          exact ENNReal.ofReal_le_ofReal (hioo_eq r hr).2
        calc eLpNorm (hilbertOp β F_r) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ^ p
            ≤ (ENNReal.ofReal C *
                eLpNorm F_r (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)) ^ p :=
              ENNReal.rpow_le_rpow (hbound F_r).2 hp.le
          _ = ENNReal.ofReal C ^ p *
                eLpNorm F_r (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp.le
          _ ≤ ENNReal.ofReal (C ^ p) *
                ENNReal.ofReal (c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg hC.le hp.le]
              exact mul_le_mul_right hF_norm _
          _ = ENNReal.ofReal (C ^ p * c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le p), mul_assoc]
      have htot_ge : ENNReal.ofReal (∫ x in Set.Ioo r 1,
            ‖hilbertOp β F_r x‖ ^ p * ((weightOmega Φ ε x) ^ k * x ^ α)) ≤
          eLpNorm (hilbertOp β F_r) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ^ p := by
        rw [eLpNorm_lineWeightMeasure_eq hΦ.isGrowthFunction ε k α hp
            (stronglyMeasurable_hilbertOp β (Lp.stronglyMeasurable F_r)).aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
          ofReal_integral_eq_lintegral_ofReal hhop_int
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
              mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
                (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k)
                  (Real.rpow_nonneg (hr.trans hx.1).le α))))]
        refine (lintegral_mono_set (s := Set.Ioo r 1) (t := Set.Ioi 0)
          fun _ hx ↦ hr.trans hx.1).trans_eq' ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx.1
        rw [lineWeightDensity_apply, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, mul_comm]
      have hcomb : c_lo * (weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)) * Real.log (1 / r) ≤
          C ^ p * c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α)) :=
        hlo_int.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hC.le p) hc_up_pos.le)
          (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k)
            (Real.rpow_nonneg hr.le (1 + α))))).mp (htot_ge.trans hup_norm))
      have hwpos : 0 < (weightOmega Φ ε r) ^ k := Real.rpow_pos_of_pos (weightOmega_pos Φ ε r) k
      have hrppos : 0 < r ^ (p * (1 + β)) := Real.rpow_pos_of_pos hr _
      have hr_eq : r ^ (1 + α) = r ^ (p * (1 + β)) := by
        rw [show 1 + α = p * (1 + β) by linarith]
      have h1 : (c_lo * Real.log (1 / r)) * ((weightOmega Φ ε r) ^ k * r ^ (p * (1 + β))) ≤
          (C ^ p * c_up) * ((weightOmega Φ ε r) ^ k * r ^ (p * (1 + β))) := by
        calc (c_lo * Real.log (1 / r)) * ((weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)))
            = c_lo * (weightOmega Φ ε r) ^ k * r ^ (p * (1 + β)) * Real.log (1 / r) := by ring
          _ ≤ C ^ p * c_up * ((weightOmega Φ ε r) ^ k * r ^ (1 + α)) := hcomb
          _ = (C ^ p * c_up) * ((weightOmega Φ ε r) ^ k * r ^ (p * (1 + β))) := by rw [hr_eq]
      exact le_of_mul_le_mul_right h1 (mul_pos hwpos hrppos)
    let r₀ : ℝ := min (1 / 2) (Real.exp (-(C ^ p * c_up / c_lo + 1)))
    have hr₀pos : 0 < r₀ := lt_min (by norm_num) (Real.exp_pos _)
    have hr₀lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlog_ge : C ^ p * c_up / c_lo + 1 ≤ Real.log (1 / r₀) := by
      rw [one_div, Real.log_inv, le_neg]
      calc Real.log r₀ ≤ Real.log (Real.exp (-(C ^ p * c_up / c_lo + 1))) :=
            Real.log_le_log hr₀pos (min_le_right _ _)
        _ = -(C ^ p * c_up / c_lo + 1) := Real.log_exp _
    have hcontra := hlog_bound hr₀pos hr₀lt1
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hc_lo_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc_lo_pos.ne', mul_one] at hmul
    linarith

/-- **Theorem (`thm:q1`)**: For $\alpha, \beta > -1$, an admissible growth function
$\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon} \in \{0, 1\}^2$, and
$k \in \mathbb{R}$, the Hilbert-type operator $H_\beta$ is bounded on
$L^1((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$ if and only if
$\beta > \alpha$. -/
theorem hilbertOp_bounded_iff_of_eq_one {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) :
    IsHilbertOpBounded Φ ε k α β 1 ↔ α < β :=
  ⟨fun hbd ↦ by linarith [param_lt_of_isHilbertOpBounded hΦ hα hβ zero_lt_one ε k hbd],
    fun hαβ ↦ hilbertOp_bounded_of_eq_one hΦ hα hβ hαβ ε k⟩

/-- **Theorem (`thm:qlarge`)**: For $1 < p < \infty$, $\alpha, \beta > -1$, an admissible growth
function $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon} \in \{0, 1\}^2$, and
$k \in \mathbb{R}$, the Hilbert-type operator $H_\beta$ is bounded on
$L^p((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$ if and only if
$\alpha + 1 < p(\beta + 1)$. -/
theorem hilbertOp_bounded_iff_of_one_lt {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 < p) (ε : Bool × Bool) (k : ℝ) :
    IsHilbertOpBounded Φ ε k α β p ↔ α + 1 < p * (β + 1) :=
  ⟨fun hbd ↦ param_lt_of_isHilbertOpBounded hΦ hα hβ (zero_lt_one.trans hp) ε k hbd,
    fun hparam ↦ hilbertOp_bounded_of_one_lt hΦ hα hβ hp hparam ε k⟩

/-- **Theorem 2 (`thm:main2`)**: For $1 \le p < \infty$, $\alpha, \beta > -1$, an admissible growth
function $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon} \in \{0, 1\}^2$, and
$k \in \mathbb{R}$, the Hilbert-type operator $H_\beta$ is bounded on
$L^p((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$ if and only if
$\alpha + 1 < p(\beta + 1)$. -/
theorem hilbertOp_bounded_iff {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (ε : Bool × Bool) (k : ℝ) :
    IsHilbertOpBounded Φ ε k α β p ↔ α + 1 < p * (β + 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [one_mul]
    exact (hilbertOp_bounded_iff_of_eq_one hΦ hα hβ ε k).trans
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact hilbertOp_bounded_iff_of_one_lt hΦ hα hβ hp1 ε k

/-- Realization of $H_\beta$ as a bounded $\mathbb{C}$-linear operator on
$L^p((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$ for
$1 \le p < \infty$, $\alpha, \beta > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and
$\alpha + 1 < p(\beta + 1)$. -/
def hilbertOpCLM_of_lt {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < p * (β + 1)) :
    Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
  hilbertOpCLM hΦ.isGrowthFunction ε k α β
    ((hilbertOp_bounded_iff hΦ hα hβ hp ε k).mpr hparam)

end MainTheorems

end
end Papers.arxiv_2401_02507
