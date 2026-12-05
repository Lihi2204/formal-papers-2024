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

public import Papers.arxiv_2402_03942.ExtendedNorms
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Range-Quotient and Functional `L²[0, 1]` Feature Cost Constructions

This module formalizes the range-quotient linear-map cost on `ℝ^n × ℝ` and the infinite-dimensional
Hilbert-space cost on `L²[0, 1] × ℝ` from *Wasserstein distributionally robust optimization and its
tractable regularization formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh
(`arXiv:2402.03942`), under standard Lean axioms.

1. **Range-quotient norm cost on `(Fin n → ℝ) × ℝ`**: `rangeQuotientFeatureNorm`,
   `rangeQuotientNorm`, and `rangeQuotientCost`, with infimum attainment on the range of `Bᵀ`,
   closed sublevel sets and lower semicontinuity, Borel measurability, absolute homogeneity,
   properness when `B ≠ 0`, the dual-norm unit-sphere identity `‖B β‖_*` when `B ≠ 0`, and
   degenerate discrete `{0}`-indicator collapse when `B = 0`.
2. **Infinite-dimensional Hilbert space `L²[0, 1]`**: `L2Unit`, second-countability
   `instSecondCountableTopologyL2Unit`, Borel measurability `instBorelSpaceL2Unit`, integral
   representation of the `L²` inner product, `l2FeatureNorm`, `l2FeatureCost`, properness via
   constant functions, and the unit-sphere `sSup` identity `‖β‖_{L²}`.

## Main declarations

- `Papers.arxiv_2402_03942.rangeQuotientFeatureNorm`,
  `Papers.arxiv_2402_03942.rangeQuotientNorm`,
  `Papers.arxiv_2402_03942.rangeQuotientCost`,
  `Papers.arxiv_2402_03942.exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq`,
  `Papers.arxiv_2402_03942.exists_mulVec_eq_and_rangeQuotientNorm_eq`,
  `Papers.arxiv_2402_03942.lowerSemicontinuous_rangeQuotientFeatureNorm`,
  `Papers.arxiv_2402_03942.isCostFunction_rangeQuotientCost`,
  `Papers.arxiv_2402_03942.isProperExtended_rangeQuotientNorm`,
  `Papers.arxiv_2402_03942.sSup_rangeQuotientNorm_eq`.
- `Papers.arxiv_2402_03942.L2Unit`,
  `Papers.arxiv_2402_03942.instSecondCountableTopologyL2Unit`,
  `Papers.arxiv_2402_03942.instMeasurableSpaceL2Unit`,
  `Papers.arxiv_2402_03942.instBorelSpaceL2Unit`,
  `Papers.arxiv_2402_03942.l2Unit_inner_eq_setIntegral`,
  `Papers.arxiv_2402_03942.l2FeatureNorm`,
  `Papers.arxiv_2402_03942.l2FeatureCost`,
  `Papers.arxiv_2402_03942.isProperExtended_l2FeatureNorm`,
  `Papers.arxiv_2402_03942.isCostFunction_l2FeatureCost`,
  `Papers.arxiv_2402_03942.sSup_l2FeatureNorm_eq`.

## Source correspondence

- Section 4, Example 4.1(iv) & Appendix B.3 (`\label{ex:linear_regression}`, lines 1068–1073,
  1908–1929): `rangeQuotientFeatureNorm`,
  `rangeQuotientNorm`, `rangeQuotientCost`, `exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq`,
  `lowerSemicontinuous_rangeQuotientFeatureNorm`, `sSup_rangeQuotientNorm_eq`.
- Section 4, Example 4.2 & Appendix B.4 (`\label{eg:functional-LR}`,
  lines 1086–1104, 1930–1968): `L2Unit`, `l2FeatureNorm`, `l2FeatureCost`, `sSup_l2FeatureNorm_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_03942

/-! ### 1. Range-quotient norm cost on `ℝ^n × ℝ` -/

section RangeQuotient

variable {s n : ℕ} {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- Feature range-quotient extended norm `inf {‖es.symm xBar‖ | Bᵀ xBar = x}` on `Fin n → ℝ`. -/
def rangeQuotientFeatureNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (xBar : Fin s → ℝ) (_ : B.transpose.mulVec xBar = x), ENNReal.ofReal ‖es.symm xBar‖

/-- Definitional equation for `rangeQuotientFeatureNorm`. -/
theorem rangeQuotientFeatureNorm_def (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    rangeQuotientFeatureNorm es B x =
      ⨅ (xBar : Fin s → ℝ) (_ : B.transpose.mulVec xBar = x), ENNReal.ofReal ‖es.symm xBar‖ := rfl

/-- Range-quotient extended norm `inf {‖xBar‖ | Bᵀ xBar = x} + δ_{0}(y)` on `(Fin n → ℝ) × ℝ`. -/
def rangeQuotientNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  rangeQuotientFeatureNorm es B z.1 + setIndicator {0} z.2

/-- Definitional equation for `rangeQuotientNorm`. -/
theorem rangeQuotientNorm_def (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (z : (Fin n → ℝ) × ℝ) :
    rangeQuotientNorm es B z = rangeQuotientFeatureNorm es B z.1 + setIndicator {0} z.2 := rfl

/-- Range-quotient cost `d((x', y'), (x, y)) = inf {‖xBar‖ | Bᵀ xBar = x' - x} + δ_{0}(y' - y)` on
`(Fin n → ℝ) × ℝ`. -/
def rangeQuotientCost (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (z' z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  rangeQuotientNorm es B (z' - z)

/-- Definitional equation for `rangeQuotientCost`. -/
theorem rangeQuotientCost_def (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (z' z : (Fin n → ℝ) × ℝ) :
    rangeQuotientCost es B z' z = rangeQuotientNorm es B (z' - z) := rfl

/-- When `x` is not in the range of `Bᵀ`, `rangeQuotientFeatureNorm es B x = ⊤`. -/
theorem rangeQuotientFeatureNorm_eq_top_of_not_exists (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : ¬ ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x) :
    rangeQuotientFeatureNorm es B x = ⊤ := by
  rw [rangeQuotientFeatureNorm_def]
  refine iInf_eq_top.2 fun xBar ↦ iInf_eq_top.2 fun hxBar ↦ ?_
  exact (hx ⟨xBar, hxBar⟩).elim

/-- **Infimum attainment for `rangeQuotientFeatureNorm`**: whenever `x` lies in the range of `Bᵀ`,
the infimum defining `rangeQuotientFeatureNorm es B x` is attained at some `xBar*` with
`Bᵀ xBar* = x`. -/
theorem exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x) :
    ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x ∧
      rangeQuotientFeatureNorm es B x = ENNReal.ofReal ‖es.symm xBar‖ := by
  obtain ⟨xBar₀, hxBar₀⟩ := hx
  let u₀ : Es := es.symm xBar₀
  have : FiniteDimensional ℝ Es := es.symm.finiteDimensional
  have : ProperSpace Es := ProperSpace.of_locallyCompactSpace ℝ
  let T : Es →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u ↦ B.transpose.mulVec (es u)
      map_add' := fun u v ↦ by simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c u ↦ by simp [map_smul, Matrix.mulVec_smul] }
  let K : Set Es := {u : Es | T u = x} ∩ Metric.closedBall 0 ‖u₀‖
  have hT_closed : IsClosed {u : Es | T u = x} :=
    isClosed_singleton.preimage T.continuous_of_finiteDimensional
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : Es) ‖u₀‖).inter_left hT_closed
  have hu₀_mem : u₀ ∈ K := ⟨by simp [T, u₀, hxBar₀], mem_closedBall_zero_iff.2 le_rfl⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_cpt.exists_isMinOn ⟨u₀, hu₀_mem⟩ continuous_norm.continuousOn
  refine ⟨es uStar, by simpa [T] using huStar_mem.1, ?_⟩
  have hle : rangeQuotientFeatureNorm es B x ≤ ENNReal.ofReal ‖es.symm (es uStar)‖ :=
    iInf₂_le (es uStar) (by simpa [T] using huStar_mem.1)
  have hge : ENNReal.ofReal ‖es.symm (es uStar)‖ ≤ rangeQuotientFeatureNorm es B x := by
    rw [rangeQuotientFeatureNorm_def, es.symm_apply_apply]
    refine le_iInf₂ fun xBar hxBar ↦ ENNReal.ofReal_le_ofReal ?_
    let u : Es := es.symm xBar
    by_cases hu : ‖u‖ ≤ ‖u₀‖
    · have hu_mem : u ∈ K := ⟨by simp [T, u, hxBar], mem_closedBall_zero_iff.2 hu⟩
      exact huStar_min hu_mem
    · have huStar_le : ‖uStar‖ ≤ ‖u₀‖ := mem_closedBall_zero_iff.1 huStar_mem.2
      exact huStar_le.trans (le_of_not_ge hu)
  exact le_antisymm hle hge

/-- **Infimum attainment for `rangeQuotientNorm`**: whenever `x` lies in the range of `Bᵀ`, there
exists `xBar*` with `Bᵀ xBar* = x` and
`rangeQuotientNorm es B (x, 0) = ENNReal.ofReal ‖es.symm xBar*‖`. -/
theorem exists_mulVec_eq_and_rangeQuotientNorm_eq (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x) :
    ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x ∧
      rangeQuotientNorm es B (x, 0) = ENNReal.ofReal ‖es.symm xBar‖ := by
  obtain ⟨xBar, hxBar, hnorm⟩ := exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq es B hx
  exact ⟨xBar, hxBar, by simp [rangeQuotientNorm_def, hnorm]⟩

/-- Sublevel sets of `rangeQuotientFeatureNorm es B` are closed, hence `rangeQuotientFeatureNorm`
is **lower semicontinuous**. -/
theorem lowerSemicontinuous_rangeQuotientFeatureNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) :
    LowerSemicontinuous (rangeQuotientFeatureNorm es B) := by
  have : FiniteDimensional ℝ Es := es.symm.finiteDimensional
  have : ProperSpace Es := ProperSpace.of_locallyCompactSpace ℝ
  let T : Es →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u ↦ B.transpose.mulVec (es u)
      map_add' := fun u v ↦ by simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c u ↦ by simp [map_smul, Matrix.mulVec_smul] }
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · simp [isClosed_univ]
  · have hsub_eq : rangeQuotientFeatureNorm es B ⁻¹' Set.Iic c =
        T '' Metric.closedBall 0 c.toReal := by
      ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · have hx_lt : rangeQuotientFeatureNorm es B x < ⊤ :=
          lt_of_le_of_lt hx (lt_top_iff_ne_top.2 hc_top)
        have hex : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x := by
          by_contra hnot
          rw [rangeQuotientFeatureNorm_eq_top_of_not_exists es B hnot] at hx_lt
          exact lt_irrefl ⊤ hx_lt
        obtain ⟨xBar, hxBar, hnorm⟩ := exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq es B hex
        rw [Set.mem_preimage, Set.mem_Iic, hnorm, ← ENNReal.ofReal_toReal hc_top,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
        exact ⟨es.symm xBar, mem_closedBall_zero_iff.2 hx, by simp [T, hxBar]⟩
      · rintro ⟨u, hu, rfl⟩
        rw [Set.mem_preimage, Set.mem_Iic]
        calc
          rangeQuotientFeatureNorm es B (T u)
            ≤ ENNReal.ofReal ‖es.symm (es u)‖ :=
              iInf₂_le (es u) (by simp [T])
          _ = ENNReal.ofReal ‖u‖ := by rw [es.symm_apply_apply]
          _ ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hu)
          _ = c := ENNReal.ofReal_toReal hc_top
    rw [hsub_eq]
    exact ((isCompact_closedBall (0 : Es) c.toReal).image
      T.continuous_of_finiteDimensional).isClosed

/-- `rangeQuotientFeatureNorm es B` is Borel measurable. -/
theorem measurable_rangeQuotientFeatureNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) :
    Measurable (rangeQuotientFeatureNorm es B) :=
  (lowerSemicontinuous_rangeQuotientFeatureNorm es B).measurable

/-- `rangeQuotientFeatureNorm es B` is absolutely homogeneous on `Fin n → ℝ`. -/
theorem isAbsHomogeneous_rangeQuotientFeatureNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) :
    IsAbsHomogeneous (rangeQuotientFeatureNorm es B) := by
  intro t x
  by_cases ht : t = 0
  · subst ht
    have h0 : rangeQuotientFeatureNorm es B 0 = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      have hle : rangeQuotientFeatureNorm es B 0 ≤ ENNReal.ofReal ‖es.symm 0‖ :=
        iInf₂_le 0 (by simp)
      simpa using hle
    simp [h0]
  · have hinv_pos : ENNReal.ofReal |t⁻¹| ≠ 0 :=
      (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero ht))).ne'
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.mul_le_mul_iff_right hinv_pos ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ ht, abs_one,
        ENNReal.ofReal_one, one_mul, rangeQuotientFeatureNorm_def]
      refine le_iInf₂ fun xBar hxBar ↦ ?_
      have hxBar' : B.transpose.mulVec (t • xBar) = t • x := by
        rw [Matrix.mulVec_smul, hxBar]
      calc
        ENNReal.ofReal |t⁻¹| * rangeQuotientFeatureNorm es B (t • x)
          ≤ ENNReal.ofReal |t⁻¹| * ENNReal.ofReal ‖es.symm (t • xBar)‖ := by
            gcongr
            exact iInf₂_le (t • xBar) hxBar'
        _ = ENNReal.ofReal |t⁻¹| * (ENNReal.ofReal |t| * ENNReal.ofReal ‖es.symm xBar‖) := by
            rw [map_smul, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg t)]
        _ = ENNReal.ofReal ‖es.symm xBar‖ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ ht,
              abs_one, ENNReal.ofReal_one, one_mul]
    · rw [rangeQuotientFeatureNorm_def]
      refine le_iInf₂ fun xBar hxBar ↦ ?_
      have hxBar' : B.transpose.mulVec (t⁻¹ • xBar) = x := by
        rw [Matrix.mulVec_smul, hxBar, smul_smul, inv_mul_cancel₀ ht, one_smul]
      calc
        ENNReal.ofReal |t| * rangeQuotientFeatureNorm es B x
          ≤ ENNReal.ofReal |t| * ENNReal.ofReal ‖es.symm (t⁻¹ • xBar)‖ := by
            gcongr
            exact iInf₂_le (t⁻¹ • xBar) hxBar'
        _ = ENNReal.ofReal |t| * (ENNReal.ofReal |t⁻¹| * ENNReal.ofReal ‖es.symm xBar‖) := by
            rw [map_smul, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
        _ = ENNReal.ofReal ‖es.symm xBar‖ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ ht,
              abs_one, ENNReal.ofReal_one, one_mul]

/-- `rangeQuotientNorm es B` is absolutely homogeneous on `(Fin n → ℝ) × ℝ`. -/
theorem isAbsHomogeneous_rangeQuotientNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) :
    IsAbsHomogeneous (rangeQuotientNorm es B) := by
  intro t z
  rw [rangeQuotientNorm_def, rangeQuotientNorm_def, Prod.smul_fst, Prod.smul_snd,
    (isAbsHomogeneous_rangeQuotientFeatureNorm es B).apply t z.1,
    isAbsHomogeneous_setIndicator_singleton_zero ℝ t z.2, ← mul_add]

/-- `rangeQuotientCost es B` is a cost function on `(Fin n → ℝ) × ℝ`. -/
theorem isCostFunction_rangeQuotientCost (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) :
    IsCostFunction (rangeQuotientCost es B) := by
  have hm1 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      rangeQuotientFeatureNorm es B (p.1.1 - p.2.1) :=
    (measurable_rangeQuotientFeatureNorm es B).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hm2 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      setIndicator {(0 : ℝ)} (p.1.2 - p.2.2) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  exact isCostFunction_sub_of_isAbsHomogeneous (isAbsHomogeneous_rangeQuotientNorm es B)
    (hm1.add hm2)

/-- `rangeQuotientNorm es B` vanishes only at `0`. -/
theorem rangeQuotientNorm_eq_zero_iff (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    (B : Matrix (Fin s) (Fin n) ℝ) (z : (Fin n → ℝ) × ℝ) :
    rangeQuotientNorm es B z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (isAbsHomogeneous_rangeQuotientNorm es B).map_zero⟩
  rw [rangeQuotientNorm_def, add_eq_zero] at h
  rcases h with ⟨h1, h2⟩
  have hz2 : z.2 = 0 := by
    by_contra hne
    rw [setIndicator_of_notMem (by simpa using hne)] at h2
    exact ENNReal.top_ne_zero h2
  have hex : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = z.1 := by
    by_contra hnot
    rw [rangeQuotientFeatureNorm_eq_top_of_not_exists es B hnot] at h1
    exact ENNReal.top_ne_zero h1
  obtain ⟨xBar, hxBar, hnorm⟩ := exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq es B hex
  rw [hnorm, ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
  have hxBar0 : xBar = 0 := by simpa using congrArg es h1
  have hz1 : z.1 = 0 := by rw [← hxBar, hxBar0, Matrix.mulVec_zero]
  exact Prod.ext hz1 hz2

/-- When `B ≠ 0`, `rangeQuotientNorm es B` is proper. -/
theorem isProperExtended_rangeQuotientNorm (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    {B : Matrix (Fin s) (Fin n) ℝ} (hB : B ≠ 0) :
    IsProperExtended (rangeQuotientNorm es B) := by
  have hij : ∃ (i : Fin s) (j : Fin n), B i j ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hB (Matrix.ext fun i j ↦ hnot i j)
  obtain ⟨i, j, hij⟩ := hij
  let x₀ : Fin n → ℝ := B.transpose.mulVec (Pi.single i 1)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hj := congrFun h0 j
    simp [x₀, hij] at hj
  have h0 : rangeQuotientNorm es B (x₀, 0) ≠ 0 := by
    intro hzero
    rw [rangeQuotientNorm_eq_zero_iff] at hzero
    exact hx₀_ne (congrArg Prod.fst hzero)
  have htop : rangeQuotientNorm es B (x₀, 0) ≠ ⊤ := by
    have hle : rangeQuotientFeatureNorm es B x₀ ≤ ENNReal.ofReal ‖es.symm (Pi.single i 1)‖ := by
      rw [rangeQuotientFeatureNorm_def]
      exact iInf₂_le (f := fun xBar' (_ : B.transpose.mulVec xBar' = x₀) ↦
        ENNReal.ofReal ‖es.symm xBar'‖) (Pi.single i 1) rfl
    have hle' : rangeQuotientNorm es B (x₀, 0) ≤ ENNReal.ofReal ‖es.symm (Pi.single i 1)‖ := by
      rw [rangeQuotientNorm_def, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero]
      exact hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle'
  exact ((isAbsHomogeneous_rangeQuotientNorm es B).isProperExtended_iff_exists_ne_zero_ne_top).2
    ⟨(x₀, 0), h0, htop⟩

/-- Dual-norm unit-sphere identity for `rangeQuotientNorm es B` when `B ≠ 0`:
`sup {|y - ⟨β, x⟩| | inf {‖xBar‖ | Bᵀ xBar = x} + δ_{0}(y) = 1} = ‖B β‖_*`. -/
theorem sSup_rangeQuotientNorm_eq (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    {B : Matrix (Fin s) (Fin n) ℝ} (hB : B ≠ 0) (β : Fin n → ℝ) :
    sSup ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | rangeQuotientNorm es B z = 1}) =
      dualNorm es (B.mulVec β) := by
  have hs_ne : Nonempty (Fin s) := by
    by_contra hnot
    have hempty : IsEmpty (Fin s) := not_nonempty_iff.1 hnot
    exact hB (Matrix.ext fun i _ ↦ IsEmpty.elim hempty i)
  have hdot_adj : ∀ (v : Fin n → ℝ) (w : Fin s → ℝ),
      dotProduct v (B.transpose.mulVec w) = dotProduct (B.mulVec v) w := fun v w ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  let S : Set ℝ := (fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
    {z : (Fin n → ℝ) × ℝ | rangeQuotientNorm es B z = 1}
  have hmem_ub : ∀ r ∈ S, r ≤ dualNorm es (B.mulVec β) := by
    rintro _ ⟨⟨x, y⟩, hz, rfl⟩
    rw [Set.mem_ofPred_eq, rangeQuotientNorm_def] at hz
    have hy : y = 0 := by
      by_contra hne
      have htop : rangeQuotientFeatureNorm es B x + setIndicator {(0 : ℝ)} y = ⊤ := by
        simp [hne]
      rw [htop] at hz
      exact ENNReal.top_ne_one hz
    subst hy
    simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero] at hz
    have hex : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x := by
      by_contra hnot
      rw [rangeQuotientFeatureNorm_eq_top_of_not_exists es B hnot] at hz
      exact ENNReal.top_ne_one hz
    obtain ⟨xBar, hxBar, hnorm⟩ := exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq es B hex
    rw [hnorm, ENNReal.ofReal_eq_one] at hz
    dsimp only
    rw [zero_sub, abs_neg, ← hxBar, hdot_adj]
    simpa [hz] using abs_dotProduct_le_dualNorm_mul_norm_symm es (B.mulVec β) xBar
  have hbdd : BddAbove S := ⟨dualNorm es (B.mulVec β), hmem_ub⟩
  have hmem : dualNorm es (B.mulVec β) ∈ S := by
    by_cases hD : dualNorm es (B.mulVec β) = 0
    · obtain ⟨z₀, hz₀⟩ := isProperExtended_rangeQuotientNorm es hB
      have hz₀' := hz₀
      rw [rangeQuotientNorm_def] at hz₀'
      have hy₀ : z₀.2 = 0 := by
        by_contra hne
        have htop : rangeQuotientFeatureNorm es B z₀.1 + setIndicator {(0 : ℝ)} z₀.2 = ⊤ := by
          simp [hne]
        rw [htop] at hz₀'
        exact ENNReal.top_ne_one hz₀'
      have hex₀ : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = z₀.1 := by
        by_contra hnot
        rw [rangeQuotientFeatureNorm_eq_top_of_not_exists es B hnot,
          hy₀, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero] at hz₀'
        exact ENNReal.top_ne_one hz₀'
      obtain ⟨xBar₀, hxBar₀⟩ := hex₀
      have hBβ : B.mulVec β = 0 := (dualNorm_eq_zero_iff es (B.mulVec β)).1 hD
      refine ⟨z₀, hz₀, ?_⟩
      dsimp only
      rw [hy₀, zero_sub, abs_neg, ← hxBar₀, hdot_adj, hD, hBβ, zero_dotProduct, abs_zero]
    · have hD_pos : 0 < dualNorm es (B.mulVec β) :=
        lt_of_le_of_ne (dualNorm_nonneg es _) (Ne.symm hD)
      obtain ⟨xBar, hxBar_norm, hxBar_dot⟩ :=
        exists_unit_norm_dotProduct_eq_dualNorm es (B.mulVec β)
      let x : Fin n → ℝ := B.transpose.mulVec xBar
      have hge1 : 1 ≤ rangeQuotientFeatureNorm es B x := by
        rw [rangeQuotientFeatureNorm_def]
        refine le_iInf₂ fun xBar' hxBar' ↦ ?_
        have hdot_eq : |dotProduct (B.mulVec β) xBar'| = dualNorm es (B.mulVec β) := by
          rw [← hdot_adj, hxBar']
          dsimp only [x]
          rw [hdot_adj, dotProduct_comm (B.mulVec β) xBar, hxBar_dot, abs_of_pos hD_pos]
        have hle := abs_dotProduct_le_dualNorm_mul_norm_symm es (B.mulVec β) xBar'
        rw [hdot_eq] at hle
        have h1 : 1 ≤ ‖es.symm xBar'‖ := by nlinarith
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
      have hle1 : rangeQuotientFeatureNorm es B x ≤ 1 := by
        rw [rangeQuotientFeatureNorm_def]
        calc
          ⨅ (xBar' : Fin s → ℝ) (_ : B.transpose.mulVec xBar' = x), ENNReal.ofReal ‖es.symm xBar'‖
            ≤ ENNReal.ofReal ‖es.symm xBar‖ :=
              iInf₂_le (f := fun xBar' (_ : B.transpose.mulVec xBar' = x) ↦
                ENNReal.ofReal ‖es.symm xBar'‖) xBar rfl
          _ = 1 := by rw [hxBar_norm, ENNReal.ofReal_one]
      have hnorm_eq : rangeQuotientNorm es B (x, 0) = 1 := by
        simp [rangeQuotientNorm_def, le_antisymm hle1 hge1]
      refine ⟨(x, 0), hnorm_eq, ?_⟩
      dsimp only [x]
      rw [zero_sub, abs_neg, hdot_adj, dotProduct_comm (B.mulVec β) xBar, hxBar_dot,
        abs_of_pos hD_pos]
  exact le_antisymm (csSup_le ⟨dualNorm es (B.mulVec β), hmem⟩ hmem_ub) (le_csSup hbdd hmem)

/-- When `B = 0`, `rangeQuotientCost es 0` collapses to the discrete `{0}`-indicator cost on
`(Fin n → ℝ) × ℝ`. -/
theorem rangeQuotientCost_zero_eq_top_of_ne (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    {z' z : (Fin n → ℝ) × ℝ} (hne : z' ≠ z) :
    rangeQuotientCost es 0 z' z = ⊤ := by
  by_cases hy : z'.2 - z.2 = 0
  · have hx : (z' - z).1 ≠ 0 := fun h ↦ hne (Prod.ext (sub_eq_zero.1 h) (sub_eq_zero.1 hy))
    have hnot : ¬ ∃ xBar : Fin s → ℝ, (0 : Matrix (Fin s) (Fin n) ℝ).transpose.mulVec xBar =
        (z' - z).1 := by
      rintro ⟨xBar, hxBar⟩
      simp only [Matrix.transpose_zero, Matrix.zero_mulVec] at hxBar
      exact hx hxBar.symm
    rw [rangeQuotientCost_def, rangeQuotientNorm_def,
      rangeQuotientFeatureNorm_eq_top_of_not_exists es 0 hnot, top_add]
  · simp [rangeQuotientCost_def, rangeQuotientNorm_def, hy]

end RangeQuotient

/-! ### 2. Infinite-dimensional Hilbert space `L^2[0, 1]` -/

section FunctionalL2

/-- The Hilbert space `L²([0, 1], ℝ)` with respect to Lebesgue measure restricted to `[0, 1]`. -/
abbrev L2Unit : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- `L2Unit` is second-countable (inherited from countable generation of `ℝ` and σ-finiteness of
restricted Lebesgue measure). -/
instance instSecondCountableTopologyL2Unit : SecondCountableTopology L2Unit := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Borel measurable structure on `L2Unit`. -/
instance instMeasurableSpaceL2Unit : MeasurableSpace L2Unit := borel L2Unit

/-- `L2Unit` is a Borel space with respect to `instMeasurableSpaceL2Unit`. -/
instance instBorelSpaceL2Unit : BorelSpace L2Unit := ⟨rfl⟩

-- Verify that product Borel and singleton-measurability instances synthesize automatically.
private theorem l2Unit_prod_instances_check :
    BorelSpace (L2Unit × ℝ) ∧ BorelSpace ((L2Unit × ℝ) × (L2Unit × ℝ)) ∧
      MeasurableSingletonClass (L2Unit × ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The `L²[0, 1]` inner product equals the Lebesgue integral over `[0, 1]`. -/
theorem l2Unit_inner_eq_setIntegral (x β : L2Unit) :
    @inner ℝ L2Unit _ x β = ∫ t in Set.Icc (0 : ℝ) 1, x t * β t := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [mul_comm]

/-- Functional feature-only extended norm `‖x‖_{L²} + δ_{0}(y)` on `L2Unit × ℝ`. -/
def l2FeatureNorm (z : L2Unit × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖z.1‖ + setIndicator {0} z.2

/-- Definitional equation for `l2FeatureNorm`. -/
theorem l2FeatureNorm_def (z : L2Unit × ℝ) :
    l2FeatureNorm z = ENNReal.ofReal ‖z.1‖ + setIndicator {0} z.2 := rfl

/-- Functional feature-only cost `d((x', y'), (x, y)) = ‖x' - x‖_{L²} + δ_{0}(y' - y)` on
`L2Unit × ℝ`. -/
def l2FeatureCost (z' z : L2Unit × ℝ) : ℝ≥0∞ :=
  l2FeatureNorm (z' - z)

/-- Definitional equation for `l2FeatureCost`. -/
theorem l2FeatureCost_def (z' z : L2Unit × ℝ) :
    l2FeatureCost z' z = l2FeatureNorm (z' - z) := rfl

/-- `l2FeatureNorm` is absolutely homogeneous on `L2Unit × ℝ`. -/
theorem isAbsHomogeneous_l2FeatureNorm : IsAbsHomogeneous l2FeatureNorm := by
  intro t z
  rw [l2FeatureNorm_def, l2FeatureNorm_def, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg t),
    isAbsHomogeneous_setIndicator_singleton_zero ℝ t z.2, ← mul_add]

/-- `l2FeatureNorm` vanishes only at `0`. -/
theorem l2FeatureNorm_eq_zero_iff (z : L2Unit × ℝ) : l2FeatureNorm z = 0 ↔ z = 0 := by
  rw [l2FeatureNorm_def, add_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
  have hz2 : z.2 = 0 := by
    by_contra hne
    rw [setIndicator_of_notMem (by simpa using hne)] at h2
    exact ENNReal.top_ne_zero h2
  exact Prod.ext h1 hz2

private lemma l2Unit_norm_const_one :
    ‖MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)‖ =
      1 := by
  rw [MeasureTheory.Lp.norm_const' 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    (1 : ℝ) (by simp) (by simp)]
  have hreal : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [measureReal_def, Real.volume_Icc]
  rw [hreal, norm_one, Real.one_rpow, one_mul]

/-- `l2FeatureNorm` is proper, witnessed by the constant-`1` function `(Lp.const 2 _ 1, 0)`. -/
theorem isProperExtended_l2FeatureNorm : IsProperExtended l2FeatureNorm := by
  refine ⟨(MeasureTheory.Lp.const 2
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ), 0), ?_⟩
  rw [l2FeatureNorm_def, l2Unit_norm_const_one, ENNReal.ofReal_one,
    setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero]

/-- `l2FeatureCost` is a cost function on `L2Unit × ℝ`. -/
theorem isCostFunction_l2FeatureCost : IsCostFunction l2FeatureCost := by
  have hm1 : Measurable fun p : (L2Unit × ℝ) × (L2Unit × ℝ) ↦
      ENNReal.ofReal ‖p.1.1 - p.2.1‖ := by
    have hcont : Continuous fun p : (L2Unit × ℝ) × (L2Unit × ℝ) ↦ ‖p.1.1 - p.2.1‖ :=
      continuous_norm.comp
        ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hm2 : Measurable fun p : (L2Unit × ℝ) × (L2Unit × ℝ) ↦
      setIndicator {(0 : ℝ)} (p.1.2 - p.2.2) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  exact isCostFunction_sub_of_isAbsHomogeneous isAbsHomogeneous_l2FeatureNorm (hm1.add hm2)

/-- Unit-sphere `sSup` identity for `l2FeatureNorm`:
`sup {|y - ⟪x, β⟫| | ‖x‖_{L²} + δ_{0}(y) = 1} = ‖β‖_{L²}`. -/
theorem sSup_l2FeatureNorm_eq (β : L2Unit) :
    sSup ((fun z : L2Unit × ℝ ↦ |z.2 - @inner ℝ L2Unit _ z.1 β|) ''
      {z : L2Unit × ℝ | l2FeatureNorm z = 1}) = ‖β‖ := by
  let S : Set ℝ := (fun z : L2Unit × ℝ ↦ |z.2 - @inner ℝ L2Unit _ z.1 β|) ''
    {z : L2Unit × ℝ | l2FeatureNorm z = 1}
  have hmem_ub : ∀ r ∈ S, r ≤ ‖β‖ := by
    rintro _ ⟨⟨x, y⟩, hz, rfl⟩
    rw [Set.mem_ofPred_eq, l2FeatureNorm_def] at hz
    have hy : y = 0 := by
      by_contra hne
      have htop : ENNReal.ofReal ‖x‖ + setIndicator {(0 : ℝ)} y = ⊤ := by simp [hne]
      rw [htop] at hz
      exact ENNReal.top_ne_one hz
    subst hy
    simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
      ENNReal.ofReal_eq_one] at hz
    dsimp only
    rw [zero_sub, abs_neg]
    simpa [hz] using abs_real_inner_le_norm x β
  have hbdd : BddAbove S := ⟨‖β‖, hmem_ub⟩
  have hmem : ‖β‖ ∈ S := by
    by_cases hβ : β = 0
    · subst hβ
      let c₁ : L2Unit :=
        MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)
      refine ⟨(c₁, 0), ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, l2FeatureNorm_def]
        change ENNReal.ofReal ‖c₁‖ + setIndicator {(0 : ℝ)} 0 = 1
        rw [l2Unit_norm_const_one, ENNReal.ofReal_one,
          setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero]
      · simp
    · refine ⟨(‖β‖⁻¹ • β, 0), ?_, ?_⟩
      · have hnorm : ‖‖β‖⁻¹ • β‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hβ)]
        rw [Set.mem_ofPred_eq, l2FeatureNorm_def]
        change ENNReal.ofReal ‖‖β‖⁻¹ • β‖ + setIndicator {(0 : ℝ)} 0 = 1
        rw [hnorm, ENNReal.ofReal_one, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero]
      · have hpos : 0 < ‖β‖ := norm_pos_iff.2 hβ
        dsimp only
        rw [zero_sub, abs_neg, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, abs_of_pos hpos]
  exact le_antisymm (csSup_le ⟨‖β‖, hmem⟩ hmem_ub) (le_csSup hbdd hmem)

end FunctionalL2

end Papers.arxiv_2402_03942
