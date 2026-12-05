module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2401_02507.Weights

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^p$ Boundedness of the Hilbert-Type Operator $H_\beta$

Formalization of Section 2.2 (`thm:q1`, `thm:qlarge`, and `thm:main2`) of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba,
*Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the
upper-half space* (`arXiv:2401.02507v1`, `main.tex`,
ll. 190–208 and 314–389).

## Main declarations

* `lineWeightDensity`, `lineWeightMeasure`, `sigmaFinite_lineWeightMeasure`,
  `eLpNorm_lineWeightMeasure_eq`, `memLp_lineWeightMeasure_iff`:
  weighted Lebesgue measure $(\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy$ on
  $(0, \infty)$ and its $L^p$ characterization.
* `hilbertOp`, `hilbertOpReal`, `hilbertOpENNReal`, `norm_hilbertOp_le`,
  `enorm_hilbertOp_le`, `IsHilbertOpBounded`, `hilbertOpCLM`, `hilbertOpCLM_of_lt`:
  the Hilbert-type operator $H_\beta$, its $L^p$ boundedness predicate, and its realization as a
  continuous linear operator on $L^p((0, \infty), \omega^k(y) y^\alpha\, dy)$.
* `schur_lintegral_bound`:
  Schur's test for integral operators with nonnegative measurable kernels.
* `hilbertOp_bounded_iff_of_eq_one` (`thm:q1`), `hilbertOp_bounded_iff_of_one_lt` (`thm:qlarge`),
  and `hilbertOp_bounded_iff` (`thm:main2`):
  characterization $\alpha + 1 < p(\beta + 1)$ of $L^p$-boundedness for $1 \le p < \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 1 (`ll. 190–208`): `hilbertOp`, `lineWeightMeasure`, `\label{thm:main2}`.
* Section 2.2 (`ll. 314–389`): `\label{thm:q1}`, Schur's test (`ll. 361–378`), `\label{thm:qlarge}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

/-! ### Weighted measure and $L^p$ spaces on $(0, \infty)$ -/

section WeightedMeasure

/-- The extended nonnegative weight density
$(\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha$ on $(0, \infty)$. -/
def lineWeightDensity (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)

theorem lineWeightDensity_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α y : ℝ) :
    lineWeightDensity Φ ε k α y = ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) := rfl

@[simp, grind =]
theorem lineWeightDensity_apply (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α y : ℝ) :
    lineWeightDensity Φ ε k α y = ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) := rfl

/-- Positivity of `lineWeightDensity` on $(0, \infty)$. -/
theorem lineWeightDensity_pos (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < lineWeightDensity Φ ε k α y :=
  ENNReal.ofReal_pos.mpr
    (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) k) (Real.rpow_pos_of_pos hy α))

theorem lineWeightDensity_ne_zero (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) {y : ℝ} (hy : 0 < y) :
    lineWeightDensity Φ ε k α y ≠ 0 :=
  (lineWeightDensity_pos Φ ε k α hy).ne'

theorem lineWeightDensity_ne_top (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α y : ℝ) :
    lineWeightDensity Φ ε k α y ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem toReal_lineWeightDensity (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) {y : ℝ} (hy : 0 < y) :
    (lineWeightDensity Φ ε k α y).toReal = (weightOmega Φ ε y) ^ k * y ^ α :=
  ENNReal.toReal_ofReal
    (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k) (Real.rpow_nonneg hy.le α))

private lemma continuousOn_lineWeightReal {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    ContinuousOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) (Set.Ioi 0) :=
  ((continuousOn_weightOmega hΦ ε).rpow_const fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne').mul
    (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (Set.mem_Ioi.mp hy).ne')

/-- Global measurability of the indicator of `lineWeightDensity` on $(0, \infty)$. -/
theorem measurable_indicator_lineWeightDensity {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator (lineWeightDensity Φ ε k α)) := by
  have hm : Measurable ((Set.Ioi (0 : ℝ)).indicator
      (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α)) := by
    rw [show (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) =
        Set.piecewise (Set.Ioi 0) (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) 0 from by
      ext y; simp [Set.indicator, Set.piecewise]]
    exact (continuousOn_lineWeightReal hΦ ε k α).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ioi
  convert ENNReal.measurable_ofReal.comp hm using 1
  ext y; by_cases hy : y ∈ Set.Ioi (0 : ℝ) <;> simp [hy]

theorem aemeasurable_lineWeightDensity {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    AEMeasurable (lineWeightDensity Φ ε k α) (volume.restrict (Set.Ioi 0)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuousOn_lineWeightReal hΦ ε k α).aestronglyMeasurable measurableSet_Ioi).aemeasurable

/-- The weighted measure $(\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy$ supported
on $(0, \infty)$. -/
def lineWeightMeasure (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (lineWeightDensity Φ ε k α)

theorem lineWeightMeasure_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) :
    lineWeightMeasure Φ ε k α =
      (volume.restrict (Set.Ioi 0)).withDensity (lineWeightDensity Φ ε k α) := rfl

theorem lineWeightMeasure_eq_withDensity_indicator (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) :
    lineWeightMeasure Φ ε k α =
      volume.withDensity ((Set.Ioi (0 : ℝ)).indicator (lineWeightDensity Φ ε k α)) :=
  (withDensity_indicator measurableSet_Ioi (lineWeightDensity Φ ε k α)).symm

/-- The weighted measure `lineWeightMeasure Φ ε k α` is $\sigma$-finite whenever `Φ` is a growth
function. -/
theorem sigmaFinite_lineWeightMeasure {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    SigmaFinite (lineWeightMeasure Φ ε k α) := by
  let S : ℕ → Set ℝ := fun n ↦ if n = 0 then Set.Iic 0 else Set.Ioc (1 / (n : ℝ)) (n : ℝ)
  refine ⟨⟨S, fun n ↦ ?_, fun n ↦ ?_, ?_⟩⟩
  · cases n with
    | zero => simp [S]
    | succ n => simp [S]
  · cases n with
    | zero =>
      dsimp [S]; rw [lineWeightMeasure, withDensity_apply _ measurableSet_Iic]
      have h0 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic]
        have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ := Set.Iic_inter_Ioi.trans (Set.Ioc_self 0)
        simp [hinter]
      simp [Measure.restrict_eq_zero.mpr h0]
    | succ n =>
      dsimp [S]; rw [lineWeightMeasure, withDensity_apply _ measurableSet_Ioc]
      have ha : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have hsub : Set.Ioc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ioi 0 :=
        fun _ hx ↦ ha.trans hx.1
      rw [Measure.restrict_restrict_of_subset hsub]
      have hint : IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α)
          (Set.Icc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) :=
        ((continuousOn_lineWeightReal hΦ ε k α).mono
          fun _ hx ↦ ha.trans_le (Set.mem_Icc.mp hx).1).integrableOn_Icc
      have hfin := (hint.mono_set Set.Ioc_subset_Icc_self).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun y hy ↦ ?_))) hfin
      have hw0 : 0 ≤ (weightOmega Φ ε y) ^ k * y ^ α :=
        mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k)
          (Real.rpow_nonneg (ha.trans hy.1).le α)
      rw [Real.eNorm_eq_ofReal hw0]; rfl
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, by simp [S, hx]⟩
    · obtain ⟨m, hm1⟩ := exists_nat_gt x
      obtain ⟨r, hr⟩ := exists_nat_gt x⁻¹
      let n : ℕ := max m r + 1
      refine ⟨n, ?_⟩
      have hn0 : n ≠ 0 := Nat.succ_ne_zero _
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hxn : x ≤ (n : ℝ) :=
        hm1.le.trans (Nat.cast_le.mpr ((le_max_left m r).trans (Nat.le_succ _)))
      have hrx : (1 : ℝ) / (n : ℝ) < x := by
        rw [one_div]
        exact inv_lt_of_inv_lt₀ hx
          (hr.trans_le (Nat.cast_le.mpr ((le_max_right m r).trans (Nat.le_succ _))))
      simp only [S, hn0, ↓reduceIte, Set.mem_Ioc, hrx, hxn, and_self]

/-- Almost everywhere wrt `lineWeightMeasure Φ ε k α`, points lie in $(0, \infty)$. -/
theorem ae_Ioi_lineWeightMeasure (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) :
    ∀ᵐ y ∂lineWeightMeasure Φ ε k α, y ∈ Set.Ioi 0 := by
  rw [ae_iff]
  change (lineWeightMeasure Φ ε k α) (Set.Ioi 0)ᶜ = 0
  rw [lineWeightMeasure, withDensity_apply _ measurableSet_Ioi.compl]
  have h0 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi 0)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]
  rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]

/-- Equality a.e. wrt `lineWeightMeasure Φ ε k α` is equivalent to equality a.e. on $(0, \infty)$
with respect to Lebesgue measure. -/
theorem lineWeightMeasure_ae_eq_iff {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) {f g : ℝ → ℂ} :
    f =ᵐ[lineWeightMeasure Φ ε k α] g ↔ f =ᵐ[volume.restrict (Set.Ioi 0)] g :=
  withDensity_ae_eq (aemeasurable_lineWeightDensity hΦ ε k α)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun _ hy ↦ lineWeightDensity_ne_zero Φ ε k α hy))

/-- Extended Lebesgue integral against `lineWeightMeasure Φ ε k α`. -/
theorem lintegral_lineWeightMeasure {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂lineWeightMeasure Φ ε k α =
      ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * g y :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀
    (μ := volume.restrict (Set.Ioi 0))
    (aemeasurable_lineWeightDensity hΦ ε k α)
    (Eventually.of_forall fun y ↦ lt_top_iff_ne_top.mpr (lineWeightDensity_ne_top Φ ε k α y)) g

/-- Formula for `eLpNorm` wrt `lineWeightMeasure Φ ε k α` for `0 < p`. -/
theorem eLpNorm_lineWeightMeasure_eq {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) {p : ℝ} (hp : 0 < p) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (lineWeightMeasure Φ ε k α)) :
    eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) =
      (∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, lintegral_lineWeightMeasure hΦ]

/-- Formula for `eLpNorm` at exponent `1` wrt `lineWeightMeasure Φ ε k α`. -/
theorem eLpNorm_one_lineWeightMeasure_eq {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (lineWeightMeasure Φ ε k α)) :
    eLpNorm f 1 (lineWeightMeasure Φ ε k α) =
      ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf, lintegral_lineWeightMeasure hΦ]

/-- Integrability wrt `lineWeightMeasure Φ ε k α` is equivalent to weighted Lebesgue integrability
on $(0, \infty)$. -/
theorem integrable_lineWeightMeasure_iff {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) {f : ℝ → ℂ} :
    Integrable f (lineWeightMeasure Φ ε k α) ↔
      IntegrableOn (fun y : ℝ ↦ ((weightOmega Φ ε y) ^ k * y ^ α) • f y) (Set.Ioi 0) := by
  rw [lineWeightMeasure_eq_withDensity_indicator,
    integrable_withDensity_iff_integrable_smul' (measurable_indicator_lineWeightDensity hΦ ε k α)
      (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Set.Ioi (0 : ℝ) <;> simp [hy, ENNReal.ofReal_lt_top]),
    ← integrable_indicator_iff measurableSet_Ioi]
  refine integrable_congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · simp only [hy, Set.indicator_of_mem, toReal_lineWeightDensity Φ ε k α (Set.mem_Ioi.mp hy)]
  · simp [hy]

/-- Membership in $L^p((0, \infty), \omega^k(y) y^\alpha\, dy)$ for `0 < p`. -/
theorem memLp_lineWeightMeasure_iff {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) {p : ℝ} (hp : 0 < p) {f : ℝ → ℂ} :
    MemLp f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) ∧
        IntegrableOn (fun y : ℝ ↦ ‖f y‖ ^ p * ((weightOmega Φ ε y) ^ k * y ^ α)) (Set.Ioi 0) := by
  constructor
  · intro hf
    have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
      hf.aestronglyMeasurable.mono_ac fun s hs ↦ by
        rw [lineWeightMeasure, withDensity_apply_eq_zero'
          (aemeasurable_lineWeightDensity hΦ ε k α)] at hs
        have hsub : s ∩ Set.Ioi 0 ⊆
            {y | lineWeightDensity Φ ε k α y ≠ 0} ∩ s := fun y hy ↦
          ⟨lineWeightDensity_ne_zero Φ ε k α (Set.mem_Ioi.mp hy.2), hy.1⟩
        have hnull : (volume.restrict (Set.Ioi 0)) (s ∩ Set.Ioi 0) = 0 := measure_mono_null hsub hs
        simpa [Measure.restrict_apply measurableSet_Ioi, Set.inter_assoc] using hnull
    have hlt : eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) < ∞ := hf.eLpNorm_lt_top
    rw [eLpNorm_lineWeightMeasure_eq hΦ ε k α hp hf.aestronglyMeasurable] at hlt
    have hint_lt : (∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ ^ p) < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
      exact lt_irrefl ∞ hlt
    have hmeas_fn : AEStronglyMeasurable
        (fun y : ℝ ↦ ‖f y‖ ^ p * ((weightOmega Φ ε y) ^ k * y ^ α))
        (volume.restrict (Set.Ioi 0)) :=
      (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable.mul
        ((continuousOn_lineWeightReal hΦ ε k α).aestronglyMeasurable measurableSet_Ioi)
    refine ⟨hmeas, hmeas_fn, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy ↦ ?_))) hint_lt
    have hw0 : 0 ≤ (weightOmega Φ ε y) ^ k * y ^ α :=
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k)
        (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le α)
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hw0),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm, mul_comm]
    rfl
  · rintro ⟨hmeas, hint⟩
    rw [memLp_iff, eLpNorm_lineWeightMeasure_eq hΦ ε k α hp
      (hmeas.mono_ac (withDensity_absolutelyContinuous _ _))]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ?_
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy ↦ ?_))) hfin)
    have hw0 : 0 ≤ (weightOmega Φ ε y) ^ k * y ^ α :=
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k)
        (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le α)
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hw0),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm, mul_comm]
    rfl

end WeightedMeasure

/-! ### Hilbert-type operator $H_\beta$ and boundedness predicate -/

section HilbertOperator

/-- The Hilbert-type integral operator $H_\beta$ on $(0, \infty)$:
$(H_\beta f)(x) = \int_0^\infty \frac{f(y)\, y^\beta}{(x + y)^{1 + \beta}}\, dy$. -/
def hilbertOp (β : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Set.Ioi 0, f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)

theorem hilbertOp_def (β : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    hilbertOp β f x = ∫ y in Set.Ioi 0, f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) := rfl

/-- The positive real Hilbert-type integral operator $H_\beta$ on $(0, \infty)$. -/
def hilbertOpReal (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi 0, f y * (y ^ β / (x + y) ^ (1 + β))

theorem hilbertOpReal_def (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hilbertOpReal β f x = ∫ y in Set.Ioi 0, f y * (y ^ β / (x + y) ^ (1 + β)) := rfl

/-- The extended nonnegative Hilbert-type integral operator on $(0, \infty)$. -/
def hilbertOpENNReal (β : ℝ) (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β)) * g y

theorem hilbertOpENNReal_def (β : ℝ) (g : ℝ → ℝ≥0∞) (x : ℝ) :
    hilbertOpENNReal β g x =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β)) * g y := rfl

/-- Pointwise dominance `‖H_β f(x)‖ ≤ H_β(|f|)(x)` for `x > 0`. -/
theorem norm_hilbertOp_le {β x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    ‖hilbertOp β f x‖ ≤ hilbertOpReal β (fun y ↦ ‖f y‖) x := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hk0 : 0 ≤ y ^ β / (x + y) ^ (1 + β) :=
    div_nonneg (Real.rpow_nonneg hypos.le β) (Real.rpow_nonneg (by linarith) _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0]

/-- Unconditional extended-norm bound `‖H_β f(x)‖ₑ ≤ H_β^+(‖f‖ₑ)(x)` for all `x > 0`. -/
theorem enorm_hilbertOp_le {β x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    ‖hilbertOp β f x‖ₑ ≤ hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hk0 : 0 ≤ y ^ β / (x + y) ^ (1 + β) :=
    div_nonneg (Real.rpow_nonneg hypos.le β) (Real.rpow_nonneg (by linarith) _)
  rw [eNorm_mul, ← ofReal_norm ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg hk0, mul_comm]

/-- A.e. equality on $(0, \infty)$ is preserved everywhere by `hilbertOp β`. -/
theorem hilbertOp_congr_ae (β : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[volume.restrict (Set.Ioi 0)] g) :
    hilbertOp β f = hilbertOp β g := by
  ext x; refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hfg] with y hy hy0
  rw [hy hy0]

/-- Strong measurability of `hilbertOp β f` when `f` is strongly measurable. -/
theorem stronglyMeasurable_hilbertOp (β : ℝ) {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (hilbertOp β f) := by
  have hm_ker : Measurable (fun q : ℝ × ℝ ↦ q.2 ^ β / (q.1 + q.2) ^ (1 + β)) :=
    (measurable_snd.pow_const β).div ((measurable_fst.add measurable_snd).pow_const (1 + β))
  have hG : StronglyMeasurable
      (Function.uncurry fun x y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) :=
    (hf.comp_measurable measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp hm_ker).stronglyMeasurable
  exact hG.integral_prod_right

/-- Boundedness of the Hilbert-type operator $H_\beta$ on
$L^p((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$:
there exists $C > 0$ such that for every $f \in L^p$, the defining integral converges for a.e.
$x > 0$ and $\|H_\beta f\|_{L^p} \le C \|f\|_{L^p}$. -/
def IsHilbertOpBounded (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α β p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
    (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
      IntegrableOn (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
    eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)

theorem isHilbertOpBounded_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α β p : ℝ) :
    IsHilbertOpBounded Φ ε k α β p =
      (∃ C : ℝ, 0 < C ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
        (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
          IntegrableOn (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
        eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)) := rfl

theorem isHilbertOpBounded_iff (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α β p : ℝ) :
    IsHilbertOpBounded Φ ε k α β p ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
        (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
          IntegrableOn (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
        eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) := Iff.rfl

/-- Membership in $L^p$ of `hilbertOp β f` when `IsHilbertOpBounded` holds. -/
theorem memLp_hilbertOp_of_bounded {Φ : ℝ → ℝ} (ε : Bool × Bool) (k α β p : ℝ)
    {C : ℝ}
    (hbd : ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
      (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
        IntegrableOn (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
      eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α))
    (f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)) :
    MemLp (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
  lt_of_le_of_lt (hbd f).2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

/-- Auxiliary construction of `hilbertOpCLM` given `[Fact (1 ≤ ENNReal.ofReal p)]`. -/
def hilbertOpCLMOfFact {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool)
    (k α β p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hbd : IsHilbertOpBounded Φ ε k α β p) :
    Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
  let C : ℝ := Classical.choose hbd
  have hC : 0 < C ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
      (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
        IntegrableOn (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
      eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
    Classical.choose_spec hbd
  let toLpFn : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) →
      Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
    fun f ↦ (memLp_hilbertOp_of_bounded ε k α β p hC.2 f).toLp (hilbertOp β f)
  have hlin : IsLinearMap ℂ toLpFn :=
    { map_add := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hilbertOp_of_bounded ε k α β p hC.2 (f + g)).coeFn_toLp,
          (memLp_hilbertOp_of_bounded ε k α β p hC.2 f).coeFn_toLp,
          (memLp_hilbertOp_of_bounded ε k α β p hC.2 g).coeFn_toLp,
          Lp.coeFn_add (toLpFn f) (toLpFn g),
          (hC.2 f).1, (hC.2 g).1] with x hx1 hx2 hx3 hx4 hxf hxg
        change (⇑(toLpFn (f + g))) x = (⇑(toLpFn f + toLpFn g)) x
        rw [hx1, hx4, Pi.add_apply, hx2, hx3]
        have hfg : (⇑(f + g) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] (⇑f + ⇑g : ℝ → ℂ) :=
          (lineWeightMeasure_ae_eq_iff hΦ ε k α).mp (Lp.coeFn_add f g)
        have heq1 : hilbertOp β (⇑(f + g)) x =
            ∫ y in Set.Ioi 0, (f y + g y) * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ) := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hfg] with y hy hyI
          rw [hy hyI, Pi.add_apply]
        rw [heq1, hilbertOp_def, hilbertOp_def, ← integral_add hxf hxg]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        ring
      map_smul := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hilbertOp_of_bounded ε k α β p hC.2 (c • f)).coeFn_toLp,
          (memLp_hilbertOp_of_bounded ε k α β p hC.2 f).coeFn_toLp,
          Lp.coeFn_smul c (toLpFn f)] with x hx1 hx2 hx3
        change (⇑(toLpFn (c • f))) x = (⇑(c • toLpFn f)) x
        rw [hx1, hx3, Pi.smul_apply, hx2, smul_eq_mul]
        have hcf : (⇑(c • f) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] (c • ⇑f : ℝ → ℂ) :=
          (lineWeightMeasure_ae_eq_iff hΦ ε k α).mp (Lp.coeFn_smul c f)
        have heq1 : hilbertOp β (⇑(c • f)) x =
            ∫ y in Set.Ioi 0, c * (f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ)) := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hcf] with y hy hyI
          rw [hy hyI, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [heq1, integral_const_mul, hilbertOp_def] }
  (hlin.with_bound C fun f ↦ by
    change ‖(memLp_hilbertOp_of_bounded ε k α β p hC.2 f).toLp (hilbertOp β f)‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp (f := hilbertOp β f) (hf := memLp_hilbertOp_of_bounded ε k α β p hC.2 f),
      Lp.norm_def]
    calc (eLpNorm (hilbertOp β f) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)).toReal
        ≤ (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
            (hC.2 f).2
      _ = C * ‖f‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1.le, Lp.norm_def]).toContinuousLinearMap

/-- Realization of $H_\beta$ as a bounded $\mathbb{C}$-linear operator on
$L^p((0, \infty), (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k y^\alpha\, dy)$ when
`IsHilbertOpBounded Φ ε k α β p` holds for `1 ≤ p`. -/
def hilbertOpCLM {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α β : ℝ)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hbd : IsHilbertOpBounded Φ ε k α β p) :
    Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) :=
  hilbertOpCLMOfFact hΦ ε k α β p hbd

theorem hilbertOpCLM_apply {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α β : ℝ)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hbd : IsHilbertOpBounded Φ ε k α β p)
    (f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)) :
    (hilbertOpCLM hΦ ε k α β hbd f : ℝ → ℂ) =ᵐ[lineWeightMeasure Φ ε k α] hilbertOp β f := by
  dsimp [hilbertOpCLM, hilbertOpCLMOfFact, IsBoundedLinearMap.toContinuousLinearMap,
    IsBoundedLinearMap.toLinearMap]
  exact MemLp.coeFn_toLp (memLp_hilbertOp_of_bounded ε k α β p (Classical.choose_spec hbd).2 f)

end HilbertOperator

/-! ### Schur's test on $(0, \infty)$ -/

section SchurTest

/-- **Schur's test (`ll. 361–378`)**: For conjugate exponents `1 < p, q < ∞` (`1/p + 1/q = 1`),
a nonnegative measurable kernel `K(x, y)`, and a positive measurable test function `φ`, if
`∫⁻ y, K x y * φ y ^ q ∂μ ≤ C₁ * φ x ^ q` and `∫⁻ x, K x y * φ x ^ p ∂μ ≤ C₂ * φ y ^ p`, then
the integral operator `g ↦ (x ↦ ∫⁻ y, K x y * g y ∂μ)` is bounded on $L^p(\mu)$ with norm at most
`C₁ ^ (1 / q) * C₂ ^ (1 / p)`. -/
theorem schur_lintegral_bound {μ : Measure ℝ} [SFinite μ] {p q : ℝ} (hpq : p.HolderConjugate q)
    {K : ℝ → ℝ → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ᵐ x ∂μ, φ x ≠ 0) (hφtop : ∀ᵐ x ∂μ, φ x ≠ ∞)
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞)
    (h1 : ∀ᵐ x ∂μ, ∫⁻ y, K x y * φ y ^ q ∂μ ≤ C₁ * φ x ^ q)
    (h2 : ∀ᵐ y ∂μ, ∫⁻ x, K x y * φ x ^ p ∂μ ≤ C₂ * φ y ^ p)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ p ∂μ) ^ (1 / p) ≤
      C₁ ^ (1 / q) * C₂ ^ (1 / p) * (∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h1p0 : 0 ≤ 1 / p := hpq.one_div_nonneg
  have h1q0 : 0 ≤ 1 / q := hpq.symm.one_div_nonneg
  have hpq1 : 1 / q + 1 / p = 1 := by simpa using hpq.symm.one_div_add_one_div
  have hpoint : ∀ᵐ x ∂μ,
      (∫⁻ y, K x y * g y ∂μ) ^ p ≤
        C₁ ^ (p / q) * φ x ^ p * ∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ := by
    filter_upwards [h1] with x hx1
    have hsplit : (fun y : ℝ ↦ K x y * g y) =ᵐ[μ]
        (fun y : ℝ ↦ (K x y ^ (1 / q) * φ y) * (K x y ^ (1 / p) * ((φ y)⁻¹ * g y))) := by
      filter_upwards [hφ0, hφtop] with y hy0 hytop
      calc K x y * g y
          = K x y ^ (1 : ℝ) * ((φ y * (φ y)⁻¹) * g y) := by
            rw [ENNReal.rpow_one, ENNReal.mul_inv_cancel hy0 hytop, one_mul]
        _ = (K x y ^ (1 / q) * K x y ^ (1 / p)) * (φ y * ((φ y)⁻¹ * g y)) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ h1q0 h1p0, hpq1, mul_assoc]
        _ = (K x y ^ (1 / q) * φ y) * (K x y ^ (1 / p) * ((φ y)⁻¹ * g y)) := by ring
    have hfA : AEMeasurable (fun y : ℝ ↦ K x y ^ (1 / q) * φ y) μ :=
      ((hK.comp measurable_prodMk_left).pow_const (1 / q)).aemeasurable.mul hφ.aemeasurable
    have hgA : AEMeasurable (fun y : ℝ ↦ K x y ^ (1 / p) * ((φ y)⁻¹ * g y)) μ :=
      ((hK.comp measurable_prodMk_left).pow_const (1 / p)).aemeasurable.mul
        (hφ.inv.aemeasurable.mul hg)
    have hholder : ∫⁻ y, K x y * g y ∂μ ≤
        (∫⁻ y, K x y * φ y ^ q ∂μ) ^ (1 / q) *
          (∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ) ^ (1 / p) := by
      rw [lintegral_congr_ae hsplit]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hfA hgA).trans_eq ?_
      congr 1
      · congr 1; refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      · congr 1; refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]
    have hstep1 : ∫⁻ y, K x y * g y ∂μ ≤
        (C₁ ^ (1 / q) * φ x) * (∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ) ^ (1 / p) := by
      refine hholder.trans (mul_le_mul_left ?_ _)
      calc (∫⁻ y, K x y * φ y ^ q ∂μ) ^ (1 / q)
          ≤ (C₁ * φ x ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hx1 h1q0
        _ = C₁ ^ (1 / q) * (φ x ^ q) ^ (1 / q) := ENNReal.mul_rpow_of_nonneg _ _ h1q0
        _ = C₁ ^ (1 / q) * φ x := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    calc (∫⁻ y, K x y * g y ∂μ) ^ p
        ≤ ((C₁ ^ (1 / q) * φ x) * (∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hstep1 hp0.le
      _ = (C₁ ^ (1 / q)) ^ p * φ x ^ p *
            ((∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ = C₁ ^ (p / q) * φ x ^ p * ∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ := by
          rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hm_prod : AEMeasurable
      (Function.uncurry fun x y : ℝ ↦ (K x y * φ x ^ p) * ((φ y)⁻¹ ^ p * g y ^ p)) (μ.prod μ) :=
    ((hK.aemeasurable.mul ((hφ.pow_const p).comp measurable_fst).aemeasurable).mul
      (((hφ.inv.pow_const p).comp measurable_snd).aemeasurable.mul
        ((hg.pow_const p).comp_snd (μ := μ))))
  have hC₁pq_ne : C₁ ^ (p / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp0.le hq0.le) hC₁
  have houter : ∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ p ∂μ ≤
      C₁ ^ (p / q) * C₂ * ∫⁻ y, g y ^ p ∂μ := by
    calc ∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ p ∂μ
        ≤ ∫⁻ x, C₁ ^ (p / q) * φ x ^ p * ∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ ∂μ :=
          lintegral_mono_ae hpoint
      _ = C₁ ^ (p / q) * ∫⁻ x, φ x ^ p * ∫⁻ y, K x y * (φ y)⁻¹ ^ p * g y ^ p ∂μ ∂μ := by
          rw [← lintegral_const_mul' _ _ hC₁pq_ne]
          refine lintegral_congr fun x ↦ by ring
      _ = C₁ ^ (p / q) * ∫⁻ x, ∫⁻ y, (K x y * φ x ^ p) * ((φ y)⁻¹ ^ p * g y ^ p) ∂μ ∂μ := by
          congr 1; refine lintegral_congr_ae ?_
          filter_upwards [hφtop] with x hxtop
          have hφxp_ne : φ x ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hxtop
          rw [← lintegral_const_mul' (φ x ^ p) _ hφxp_ne]
          refine lintegral_congr fun y ↦ by ring
      _ = C₁ ^ (p / q) * ∫⁻ y, (∫⁻ x, K x y * φ x ^ p ∂μ) * ((φ y)⁻¹ ^ p * g y ^ p) ∂μ := by
          congr 1; rw [lintegral_lintegral_swap hm_prod]
          refine lintegral_congr fun y ↦ ?_
          have hf_meas : AEMeasurable (fun x : ℝ ↦ K x y * φ x ^ p) μ :=
            ((hK.comp measurable_prodMk_right).aemeasurable).mul (hφ.pow_const p).aemeasurable
          rw [← lintegral_mul_const'' ((φ y)⁻¹ ^ p * g y ^ p) hf_meas]
      _ ≤ C₁ ^ (p / q) * ∫⁻ y, (C₂ * φ y ^ p) * ((φ y)⁻¹ ^ p * g y ^ p) ∂μ := by
          refine mul_le_mul_right (lintegral_mono_ae ?_) _
          filter_upwards [h2] with y hy2
          exact mul_le_mul_left hy2 _
      _ = C₁ ^ (p / q) * C₂ * ∫⁻ y, g y ^ p ∂μ := by
          rw [mul_assoc, ← lintegral_const_mul' _ _ hC₂]
          congr 1; refine lintegral_congr_ae ?_
          filter_upwards [hφ0, hφtop] with y hy0 hytop
          calc (C₂ * φ y ^ p) * ((φ y)⁻¹ ^ p * g y ^ p)
              = C₂ * ((φ y * (φ y)⁻¹) ^ p * g y ^ p) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
            _ = C₂ * g y ^ p := by
                rw [ENNReal.mul_inv_cancel hy0 hytop, ENNReal.one_rpow, one_mul]
  calc (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ p ∂μ) ^ (1 / p)
      ≤ (C₁ ^ (p / q) * C₂ * ∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow houter h1p0
    _ = ((C₁ ^ (p / q)) ^ (1 / p) * C₂ ^ (1 / p)) * (∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p0, ENNReal.mul_rpow_of_nonneg _ _ h1p0]
    _ = C₁ ^ (1 / q) * C₂ ^ (1 / p) * (∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, show p / q * (1 / p) = 1 / q by field_simp [hp0.ne']]

end SchurTest

/-! ### Boundedness characterization on $L^p((0, \infty), \omega^k(y) y^\alpha\, dy)$ -/

section MainTheorems

/-- Sufficient extended-integral condition for `IsHilbertOpBounded`. -/
lemma isHilbertOpBounded_of_lintegral_bound {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α β p C : ℝ) (hp : 0 < p) (hC : 0 < C)
    (hbound : ∀ f : Lp ℂ (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α),
      (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
        (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α)) :
    IsHilbertOpBounded Φ ε k α β p := by
  refine ⟨C, hC, fun f ↦ ⟨?_, ?_⟩⟩
  · have hlt : (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
        (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p) ^ (1 / p) < ∞ :=
      lt_of_le_of_lt (hbound f) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
    have hint_lt : (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
        (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p) < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
      exact lt_irrefl ∞ hlt
    have hm_ker : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (q.2 ^ β / (q.1 + q.2) ^ (1 + β)) * ‖f q.2‖ₑ) :=
      (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const β).div
        ((measurable_fst.add measurable_snd).pow_const (1 + β)))).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).eNorm
    have hm_hop : Measurable (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ)) :=
      hm_ker.lintegral_prod_right
    have hae_fin : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
        lineWeightDensity Φ ε k α x * (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p ≠ ∞ :=
      (ae_lt_top' ((aemeasurable_lineWeightDensity hΦ ε k α).mul
        (hm_hop.pow_const p).aemeasurable) hint_lt.ne).mono fun _ h ↦ h.ne
    have hm_int : ∀ x : ℝ, AEStronglyMeasurable
        (fun y : ℝ ↦ f y * ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) := fun x ↦
      ((Lp.stronglyMeasurable f).mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const β).div
          ((measurable_const.add measurable_id).pow_const (1 + β)))).stronglyMeasurable
        ).aestronglyMeasurable
    refine withDensity_absolutelyContinuous _ _ ?_
    filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ioi] with x hxfin hxpos
    have hd0 : lineWeightDensity Φ ε k α x ≠ 0 := lineWeightDensity_ne_zero Φ ε k α hxpos
    have hpow_lt : (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ p < ∞ := by
      rw [lt_top_iff_ne_top]
      exact fun htop ↦ hxfin (by rw [htop, ENNReal.mul_top hd0])
    have hhop_lt : hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hp] at hpow_lt
      exact lt_irrefl ∞ hpow_lt
    refine ⟨hm_int x, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy ↦ ?_))) hhop_lt
    have hk0 : 0 ≤ y ^ β / (x + y) ^ (1 + β) :=
      div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le β)
        (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hxpos, Set.mem_Ioi.mp hy]) _)
    rw [eNorm_mul, ← ofReal_norm ((y ^ β / (x + y) ^ (1 + β) : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg hk0, mul_comm]
  · rw [eLpNorm_lineWeightMeasure_eq hΦ ε k α hp
      (stronglyMeasurable_hilbertOp β (Lp.stronglyMeasurable f)).aestronglyMeasurable]
    refine (ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun x hx ↦ mul_le_mul_right
        (ENNReal.rpow_le_rpow (enorm_hilbertOp_le hx f) hp.le) _)))
      (one_div_nonneg.mpr hp.le)).trans (hbound f)

/-- Sufficiency in **Theorem (`thm:q1`)** (`ll. 325`): for $\alpha, \beta > -1$ with
$\beta > \alpha$, $H_\beta$ is bounded on $L^1((0, \infty), \omega^k(y) y^\alpha\, dy)$. -/
theorem hilbertOp_bounded_of_eq_one {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hαβ : α < β) (ε : Bool × Bool) (k : ℝ) :
    IsHilbertOpBounded Φ ε k α β 1 := by
  have hβ1 : 0 < 1 + β := by linarith only [hβ]
  obtain ⟨_, c₂, _, hc₂, hfr⟩ :=
    integral_weightOmega_rpow_forelliRudin_Ioi_equiv hΦ (show 0 < β - α by linarith) hα ε k
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le (by assumption) hc₂
  refine isHilbertOpBounded_of_lintegral_bound hΦ.isGrowthFunction ε k α β 1 c₂
    zero_lt_one hc₂pos fun f ↦ ?_
  have h1 : eLpNorm (⇑f) (ENNReal.ofReal 1) (lineWeightMeasure Φ ε k α) =
      ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ := by
    have hp1 : (ENNReal.ofReal 1 : ℝ≥0∞) = 1 := ENNReal.ofReal_one
    calc eLpNorm (⇑f) (ENNReal.ofReal 1) (lineWeightMeasure Φ ε k α)
        = eLpNorm (⇑f) 1 (lineWeightMeasure Φ ε k α) := by congr 1
      _ = ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ :=
          eLpNorm_one_lineWeightMeasure_eq hΦ.isGrowthFunction ε k α (Lp.aestronglyMeasurable f)
  rw [one_div_one, ENNReal.rpow_one, h1]
  have hm_prod : AEMeasurable (Function.uncurry fun x y : ℝ ↦
      lineWeightDensity Φ ε k α x * (ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β)) * ‖f y‖ₑ))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    have hm1 : Measurable (fun q : ℝ × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (lineWeightDensity Φ ε k α) q.1) :=
      (measurable_indicator_lineWeightDensity hΦ.isGrowthFunction ε k α).comp measurable_fst
    have hm2 : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (q.2 ^ β / (q.1 + q.2) ^ (1 + β)) * ‖f q.2‖ₑ) :=
      (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const β).div
        ((measurable_fst.add measurable_snd).pow_const (1 + β)))).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).eNorm
    refine (hm1.mul hm2).aemeasurable.congr ?_
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0)),
        q.1 ∈ Set.Ioi 0 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Eventually.of_forall fun _ ↦ hx
    filter_upwards [hae1] with q hq
    simp [hq, Function.uncurry]
  calc ∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
        (hilbertOpENNReal β (fun y ↦ ‖f y‖ₑ) x) ^ (1 : ℝ)
      = ∫⁻ x in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
          lineWeightDensity Φ ε k α x *
            (ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β)) * ‖f y‖ₑ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [ENNReal.rpow_one, hilbertOpENNReal_def,
          ← lintegral_const_mul' _ _ (lineWeightDensity_ne_top Φ ε k α x)]
    _ = ∫⁻ y in Set.Ioi 0,
          (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
            ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β))) * ‖f y‖ₑ := by
        rw [lintegral_lintegral_swap hm_prod]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [← lintegral_mul_const' _ _ eNorm_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    _ ≤ ∫⁻ y in Set.Ioi 0, (ENNReal.ofReal c₂ * lineWeightDensity Φ ε k α y) * ‖f y‖ₑ := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun y hy ↦ ?_)
        have hypos : 0 < y := Set.mem_Ioi.mp hy
        refine mul_le_mul_left ?_ _
        have hint_fr := integrableOn_weightOmega_rpow_forelliRudin_Ioi hΦ
          (show 0 < β - α by linarith) hα ε k hypos
        have hint_mul : IntegrableOn (fun x : ℝ ↦
            (weightOmega Φ ε x) ^ k * x ^ α * (y ^ β / (x + y) ^ (1 + β))) (Set.Ioi 0) := by
          refine IntegrableOn.congr_fun (hint_fr.mul_const (y ^ β)) (fun x _ ↦ ?_) measurableSet_Ioi
          have hexp : 1 + (β - α) + α = 1 + β := by ring
          rw [hexp, add_comm y x]; ring
        have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
            0 ≤ (weightOmega Φ ε x) ^ k * x ^ α * (y ^ β / (x + y) ^ (1 + β)) := fun x hx ↦ by
          have hxpos : 0 < x := Set.mem_Ioi.mp hx
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k)
            (Real.rpow_nonneg hxpos.le α))
            (div_nonneg (Real.rpow_nonneg hypos.le β)
              (Real.rpow_nonneg (by linarith [hβ1]) (1 + β)))
        have hlint_eq : (∫⁻ x in Set.Ioi 0, lineWeightDensity Φ ε k α x *
              ENNReal.ofReal (y ^ β / (x + y) ^ (1 + β))) =
            ENNReal.ofReal (∫ x in Set.Ioi 0,
              (weightOmega Φ ε x) ^ k * x ^ α * (y ^ β / (x + y) ^ (1 + β))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_mul
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn))]
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hxpos : 0 < x := Set.mem_Ioi.mp hx
          rw [lineWeightDensity_apply, ← ENNReal.ofReal_mul
            (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε x).le k)
              (Real.rpow_nonneg hxpos.le α))]
        rw [hlint_eq, lineWeightDensity_apply, ← ENNReal.ofReal_mul hc₂pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfr_y := (hfr y hypos).2
        have hexp : 1 + (β - α) + α = 1 + β := by ring
        have hcongr : ∫ x in Set.Ioi 0,
              (weightOmega Φ ε x) ^ k * x ^ α * (y ^ β / (x + y) ^ (1 + β)) =
            (∫ x in Set.Ioi 0,
              (weightOmega Φ ε x) ^ k * x ^ α / (y + x) ^ (1 + (β - α) + α)) * y ^ β := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [hexp, add_comm y x]; ring
        rw [hcongr]
        calc (∫ x in Set.Ioi 0,
              (weightOmega Φ ε x) ^ k * x ^ α / (y + x) ^ (1 + (β - α) + α)) * y ^ β
            ≤ (c₂ * ((weightOmega Φ ε y) ^ k * y ^ (-(β - α)))) * y ^ β :=
              mul_le_mul_of_nonneg_right hfr_y (Real.rpow_nonneg hypos.le β)
          _ = c₂ * ((weightOmega Φ ε y) ^ k * y ^ α) := by
              have hyr : y ^ (-(β - α)) * y ^ β = y ^ α := by
                rw [← Real.rpow_add hypos]; ring_nf
              calc (c₂ * ((weightOmega Φ ε y) ^ k * y ^ (-(β - α)))) * y ^ β
                  = c₂ * ((weightOmega Φ ε y) ^ k * (y ^ (-(β - α)) * y ^ β)) := by ring
                _ = c₂ * ((weightOmega Φ ε y) ^ k * y ^ α) := by rw [hyr]
    _ = ENNReal.ofReal c₂ * ∫⁻ y in Set.Ioi 0, lineWeightDensity Φ ε k α y * ‖f y‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring

end MainTheorems

end
end Papers.arxiv_2401_02507
