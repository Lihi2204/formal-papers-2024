module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02701.DualOptimization
public import Papers.arxiv_2408_02701.FairnessDiversity
public import Papers.arxiv_2408_02701.StrongDuality

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2408.02701v1`

Genuine-carrier counterexamples verifying each mathematical statement discrepancy recorded in
`README.md#formalization-notes` for `main.tex`
(`arXiv:2408.02701v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02701.errata_factorized_vs_hierarchical_primal_target`: exhibits concrete
  `Fin 2 × Fin 2` distributions with `expectedPlan S_tilde ≠ π_I` where
  `klDiv (hierarchicalModel S) (jointIdealModel (expectedPlan S_tilde) S_tilde)` differs strictly
  from `klDiv (hierarchicalModel S) (hierarchicalModel S_tilde)` and is strictly larger at
  `S_tilde` than `klDiv (hierarchicalModel S_tilde) (hierarchicalModel S_tilde)`.
* `Papers.arxiv_2408_02701.errata_paperDualObjective_strict_gap`: exhibits a concrete
  `Fin 2 × Fin 2` Slater-feasible instance where `paperDualObjective` attains `(P) + 1 > (P)` due
  to `exp(-1)` in `\label{normalization}`, whereas `repairedDualObjective` attains `(P)` with zero
  gap.
* `Papers.arxiv_2408_02701.errata_boundary_dual_unattained`: constructs an explicit boundary
  (`η = ζ = 0`) `Fin 2 × Fin 2` hyperprior problem with finite feasible primal minimum whose
  `repairedDualObjective` and `paperDualObjective` suprema match the primal minimum (up to `+ 1`)
  yet are strictly unattained on `Fin 2 → ℝ≥0`.
* `Papers.arxiv_2408_02701.errata_literalParametricHyperpriorKernel_ne`: explicit `2 × 2`
  simplex witness showing `literalParametricHyperpriorKernel ≠ parametricHyperpriorKernel`.
* `Papers.arxiv_2408_02701.errata_quadratic_line_search_equal_value_root`: explicit `ℝ²`
  quadratic witness where the unique minimizer `ρ^* = 1` strictly decreases `quadraticModel`,
  whereas the nonzero root `ρ = 2` of `q(lam_t + ρ d) = q(lam_t)` gives zero decrease.
* `Papers.arxiv_2408_02701.errata_deterministic_ot_contract_cost_le`: shows that for any
  nonnegative cost `C` on `Fin m × Fin n` and any deterministic optimal coupling `π₀`, every
  contract satisfies `contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ ≤ discreteKantorovichCost`,
  disproving strict dominance `c_{i₀, j₀} > KD₂²(μ₀, ν₀)` in deterministic OT.
* `Papers.arxiv_2408_02701.errata_fenchel_rockafellar_dual_unattained` and
  `Papers.arxiv_2408_02701.errata_box_conjugate_negative_orthant`: concrete `ℝ`
  Fenchel–Rockafellar witness where continuity of `f*` yields primal max = dual inf (`0`) without
  dual attainment on `ℝ`, plus a `Fin 3 → ℝ` witness at `lam = ![-1, -1, 0]` showing
  `g₀*(λ) = max(λ₁ η, 0) + max(λ₂ ζ, 0) + λ₃ ≠ λ₁ η + λ₂ ζ + λ₃` outside the nonnegative orthant
  (`\label{theo:fenchel_rockaff}`, Appendix `\label{appendix}`).

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`):
* `\label{eq:new_primal}`, `\label{eq:Mtilde}` (lines 378, 426):
  `errata_factorized_vs_hierarchical_primal_target`.
* `\label{eq:dual}`, `\label{normalization}` (lines 399–403):
  `errata_paperDualObjective_strict_gap`.
* `\label{eq:optKant}` (lines 413–415): `errata_boundary_dual_unattained`.
* `\label{eq:parametric_hyperprior}` (line 643):
  `errata_literalParametricHyperpriorKernel_ne`.
* `\label{eq:line_search}`, line 825 (lines 820–831):
  `errata_quadratic_line_search_equal_value_root`.
* `\label{eq:assymetric_burden_ot}` (line 1057): `errata_deterministic_ot_contract_cost_le`.
* `\label{theo:fenchel_rockaff}`, lines 1246–1258
  (lines 1205–1259): `errata_fenchel_rockafellar_dual_unattained`,
  `errata_box_conjugate_negative_orthant`.

## Formalization Notes

All items proved in this module are formal counterexamples witnessing the statement discrepancies
documented in `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

private lemma half_add_half_ennreal_errata :
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
  exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)

private def unifFin2Errata : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1

private instance instIsProbabilityMeasureUnifFin2Errata : IsProbabilityMeasure unifFin2Errata := by
  refine ⟨?_⟩
  simp only [unifFin2Errata, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
    half_add_half_ennreal_errata]

private lemma unifFin2Errata_singleton (x : Fin 2) :
    unifFin2Errata {x} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  fin_cases x <;> simp [unifFin2Errata, ENNReal.smul_def]

private lemma prod_unifFin2Errata_singleton (z : Fin 2 × Fin 2) :
    (unifFin2Errata.prod unifFin2Errata) {z} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rcases z with ⟨x, y⟩
  rw [show ({(x, y)} : Set (Fin 2 × Fin 2)) = {x} ×ˢ {y} by ext ⟨a, b⟩; simp,
    Measure.prod_prod, unifFin2Errata_singleton, unifFin2Errata_singleton]
  exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) * 2⁻¹ = 4⁻¹)

/-! ### 1. Discrepancy in primal target (`\label{eq:new_primal}` vs `\label{eq:Mtilde}`) -/

/-- Counterexample to the literal factorized target in `\label{eq:new_primal}` (`main.tex` line
378): on `Fin 2 × Fin 2` with `π_I = unifFin2Errata.prod unifFin2Errata` and symmetric two-atom
`S_I = 2⁻¹ • δ_{π₁} + 2⁻¹ • δ_{π₂}` (`π₁ = δ_{(0,0)}`, `π₂ = δ_{(1,1)}`), the adapted
hyperprior equals `S_I`, `expectedPlan S_tilde ≠ π_I`,
`klDiv (hierarchicalModel (δ_{π₁})) (jointIdealModel (expectedPlan S_tilde) S_tilde)` differs
strictly from `klDiv (hierarchicalModel (δ_{π₁})) (hierarchicalModel S_tilde)`, and `S_tilde`
receives strictly positive divergence `klDiv (hierarchicalModel S_tilde)
(jointIdealModel (expectedPlan S_tilde) S_tilde) > 0` against the literal target whereas
`klDiv (hierarchicalModel S_tilde) (hierarchicalModel S_tilde) = 0`. -/
theorem errata_factorized_vs_hierarchical_primal_target :
    ∃ (π_I : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure π_I)
      (S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2))) (_ : IsProbabilityMeasure S_I)
      (S : Measure (ProbabilityMeasure (Fin 2 × Fin 2))) (_ : IsProbabilityMeasure S),
      let S_tilde := normalizedAdaptedHyperprior S_I π_I
      0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I ∧
        expectedPlan S_tilde ≠ π_I ∧
        klDiv (hierarchicalModel S) (hierarchicalModel S_tilde) ≠
          klDiv (hierarchicalModel S) (jointIdealModel (expectedPlan S_tilde) S_tilde) ∧
        klDiv (hierarchicalModel S_tilde) (hierarchicalModel S_tilde) <
          klDiv (hierarchicalModel S_tilde) (jointIdealModel (expectedPlan S_tilde) S_tilde) := by
  let π₁ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨Measure.dirac (0, 0), inferInstance⟩
  let π₂ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨Measure.dirac (1, 1), inferInstance⟩
  let π_I : Measure (Fin 2 × Fin 2) := unifFin2Errata.prod unifFin2Errata
  have hne_π : π₁ ≠ π₂ := fun h ↦ by
    have h0 := congrArg (fun (π : ProbabilityMeasure (Fin 2 × Fin 2)) ↦
      (π : Measure (Fin 2 × Fin 2)) {(0, 0)}) h
    have hv1 : (π₁ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1 := by simp [π₁]
    have hv2 : (π₂ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 0 := by simp [π₂]
    rw [hv1, hv2] at h0; exact one_ne_zero h0
  let S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac π₁ + (2⁻¹ : ℝ≥0) • Measure.dirac π₂
  have hSI_prob : IsProbabilityMeasure S_I := ⟨by
    simp only [S_I, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
      half_add_half_ennreal_errata]⟩
  let _ : IsProbabilityMeasure S_I := hSI_prob
  have hm00 : Measurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
      (π : Measure (Fin 2 × Fin 2)) {(0, 0)}) := by
    simpa using (evalPlanKernel (ΩX := Fin 2) (ΩY := Fin 2)).measurable_coe
      (MeasurableSet.singleton (0, 0))
  have hm01 : Measurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
      (π : Measure (Fin 2 × Fin 2)) {(0, 1)}) := by
    simpa using (evalPlanKernel (ΩX := Fin 2) (ΩY := Fin 2)).measurable_coe
      (MeasurableSet.singleton (0, 1))
  have hne_πI : ∀ z : Fin 2 × Fin 2, π_I {z} ≠ 0 := fun z ↦ by
    rw [show π_I = _ from rfl, prod_unifFin2Errata_singleton]
    exact_mod_cast (by norm_num : (4⁻¹ : ℝ≥0) ≠ 0)
  have hkl₁ : klDiv (evalPlanKernel π₁) π_I = ENNReal.ofReal (Real.log 4) := by
    rw [evalPlanKernel_apply, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne_πI,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (π₁ : Measure (Fin 2 × Fin 2)).real {(0, 0)} = 1 := by simp [π₁, Measure.real]
    have h01 : (π₁ : Measure (Fin 2 × Fin 2)).real {(0, 1)} = 0 := by simp [π₁, Measure.real]
    have h10 : (π₁ : Measure (Fin 2 × Fin 2)).real {(1, 0)} = 0 := by simp [π₁, Measure.real]
    have h11 : (π₁ : Measure (Fin 2 × Fin 2)).real {(1, 1)} = 0 := by simp [π₁, Measure.real]
    have hp00 : π_I.real {(0, 0)} = 1 / 4 := by
      rw [Measure.real, show π_I = _ from rfl, prod_unifFin2Errata_singleton]; norm_num
    rw [h00, h01, h10, h11, hp00]
    simp only [zero_mul, add_zero, one_mul, one_div, Real.log_inv, neg_neg, Fin.isValue]
    congr 1; norm_num
  have hkl₂ : klDiv (evalPlanKernel π₂) π_I = ENNReal.ofReal (Real.log 4) := by
    rw [evalPlanKernel_apply, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne_πI,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (π₂ : Measure (Fin 2 × Fin 2)).real {(0, 0)} = 0 := by simp [π₂, Measure.real]
    have h01 : (π₂ : Measure (Fin 2 × Fin 2)).real {(0, 1)} = 0 := by simp [π₂, Measure.real]
    have h10 : (π₂ : Measure (Fin 2 × Fin 2)).real {(1, 0)} = 0 := by simp [π₂, Measure.real]
    have h11 : (π₂ : Measure (Fin 2 × Fin 2)).real {(1, 1)} = 1 := by simp [π₂, Measure.real]
    have hp11 : π_I.real {(1, 1)} = 1 / 4 := by
      rw [Measure.real, show π_I = _ from rfl, prod_unifFin2Errata_singleton]; norm_num
    rw [h00, h01, h10, h11, hp11]
    simp only [zero_mul, zero_add, one_mul, one_div, Real.log_inv, neg_neg, Fin.isValue]
    congr 1; norm_num
  have hb₁ : boltzmannWeight (klDiv (evalPlanKernel π₁) π_I) = 1 / 4 := by
    rw [hkl₁, boltzmannWeight_ofReal (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hb₂ : boltzmannWeight (klDiv (evalPlanKernel π₂) π_I) = 1 / 4 := by
    rw [hkl₂, boltzmannWeight_ofReal (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hZ_val : ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I = 1 / 4 := by
    have hm_kl := measurable_klDiv_evalPlanKernel π_I
    have hm_bw : StronglyMeasurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (klDiv (evalPlanKernel π) π_I)) :=
      (measurable_boltzmannWeight.comp hm_kl).stronglyMeasurable
    have hi₁ : Integrable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (klDiv (evalPlanKernel π) π_I))
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₁) :=
      (integrable_boltzmannWeight_comp hm_kl).smul_measure (ENNReal.coe_ne_top (r := (2⁻¹ : ℝ≥0)))
    have hi₂ : Integrable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (klDiv (evalPlanKernel π) π_I))
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₂) :=
      (integrable_boltzmannWeight_comp hm_kl).smul_measure (ENNReal.coe_ne_top (r := (2⁻¹ : ℝ≥0)))
    have hsi_rw : S_I = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₁ +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₂ := rfl
    rw [hsi_rw, integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ π₁ hm_bw, integral_dirac' _ π₂ hm_bw, hb₁, hb₂]
    simp only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]; norm_num
  have hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I := by
    rw [hZ_val]; norm_num
  have hS_tilde_eq : normalizedAdaptedHyperprior S_I π_I = S_I := by
    have huniv : adaptedHyperpriorMeasure S_I π_I Set.univ = ENNReal.ofReal (1 / 4) := by
      rw [adaptedHyperpriorMeasure_univ_eq_ofReal S_I π_I, hZ_val]
    have hw_meas : Measurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I))) :=
      (measurable_boltzmannWeight.comp (measurable_klDiv_evalPlanKernel π_I)).ennreal_ofReal
    ext A hAm
    rw [normalizedAdaptedHyperprior_def, smul_apply, smul_eq_mul, huniv,
      adaptedHyperpriorMeasure_def, withDensity_apply _ hAm, ← lintegral_indicator hAm,
      ← lintegral_const_mul _ (hw_meas.indicator hAm)]
    simp only [S_I, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ ((hw_meas.indicator hAm).const_mul _), add_apply, smul_apply,
      ENNReal.smul_def, smul_eq_mul]
    have h4 : (ENNReal.ofReal (1 / 4))⁻¹ * ENNReal.ofReal (1 / 4) = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
    have hb₁' : ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π₁) π_I)) =
        ENNReal.ofReal (1 / 4) := congrArg ENNReal.ofReal hb₁
    have hb₂' : ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π₂) π_I)) =
        ENNReal.ofReal (1 / 4) := congrArg ENNReal.ofReal hb₂
    have hprod1 : (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (1 / 4))⁻¹ * ENNReal.ofReal (1 / 4) =
        (2⁻¹ : ℝ≥0∞) := by rw [mul_assoc, h4, mul_one]
    by_cases h1 : π₁ ∈ A <;> by_cases h2 : π₂ ∈ A
    · simp only [Measure.dirac_apply' _ hAm, h1, h2, indicator_of_mem, Pi.one_apply, mul_one,
        hb₁', hb₂']
      rw [h4, mul_one]
    · simp only [Measure.dirac_apply' _ hAm, h1, h2, indicator_of_mem, indicator_of_notMem,
        not_false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero, hb₁']
      rw [h4, mul_one]
    · simp only [Measure.dirac_apply' _ hAm, h1, h2, indicator_of_mem, indicator_of_notMem,
        not_false_eq_true, Pi.one_apply, mul_one, mul_zero, zero_add, hb₂']
      rw [h4, mul_one]
    · simp only [Measure.dirac_apply' _ hAm, h1, h2, indicator_of_notMem, not_false_eq_true,
        mul_zero, add_zero]
  have hne1 : (π₁ : Measure (Fin 2 × Fin 2)) ≠ expectedPlan S_I := by
    intro hmeq
    have he := congrArg (fun μ ↦ μ {(0, 0)}) hmeq
    rw [expectedPlan_apply _ (measurableSet_singleton (0, 0)), show S_I = _ from rfl,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm00, lintegral_dirac' _ hm00,
      show (π₁ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1 by simp [π₁],
      show (π₂ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 0 by simp [π₂]] at he
    simp only [ENNReal.smul_def, smul_eq_mul, mul_one, mul_zero, add_zero] at he
    have hneq : ((1 : ℝ≥0) : ℝ≥0∞) ≠ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (by norm_num : (1 : ℝ≥0) ≠ 2⁻¹)
    exact hneq (by simpa using he)
  refine ⟨π_I, inferInstance, S_I, hSI_prob, Measure.dirac π₁, inferInstance, hZ, ?_, ?_, ?_⟩
  · intro heq; rw [hS_tilde_eq] at heq
    have h01 := congrArg (fun μ ↦ μ {(0, 1)}) heq
    rw [expectedPlan_apply _ (measurableSet_singleton (0, 1)), show S_I = _ from rfl,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm01, lintegral_dirac' _ hm01,
      show (π₁ : Measure (Fin 2 × Fin 2)) {(0, 1)} = 0 by simp [π₁],
      show (π₂ : Measure (Fin 2 × Fin 2)) {(0, 1)} = 0 by simp [π₂],
      show π_I = _ from rfl, prod_unifFin2Errata_singleton] at h01
    simp only [ENNReal.smul_def, smul_eq_mul, mul_zero, add_zero] at h01
    have hneq : ((0 : ℝ≥0) : ℝ≥0∞) ≠ ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (by norm_num : (0 : ℝ≥0) ≠ 4⁻¹)
    exact hneq (by simpa using h01)
  · let _ := isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos hZ
    rw [klDiv_hierarchicalModel_normalizedAdapted_eq,
      klDiv_hierarchicalModel_jointIdealModel_normalizedAdapted _ π_I hZ, hS_tilde_eq]
    have hne0 : (0 : ℝ≥0∞) <
        ∫⁻ π, klDiv (evalPlanKernel π) (expectedPlan S_I) ∂Measure.dirac π₁ := by
      rw [lintegral_dirac' _ (measurable_klDiv_evalPlanKernel (expectedPlan S_I)),
        evalPlanKernel_apply]
      exact pos_iff_ne_zero.mpr (mt klDiv_eq_zero_iff.mp hne1)
    have hdir_lt : klDiv (Measure.dirac π₁) S_I ≠ ∞ := by
      have hm_sing : MeasurableSingletonClass (ProbabilityMeasure (Fin 2 × Fin 2)) :=
        ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
      rw [show S_I = _ from rfl, klDiv_dirac_midpoint_of_ne hne_π]
      exact ENNReal.ofReal_ne_top
    intro heq
    have hsub := congrArg (fun x ↦ x - klDiv (Measure.dirac π₁) S_I) heq
    rw [tsub_self, ENNReal.add_sub_cancel_left hdir_lt] at hsub
    exact hne0.ne' hsub.symm
  · let _ := isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos hZ
    rw [klDiv_self, klDiv_hierarchicalModel_jointIdealModel_normalizedAdapted _ π_I hZ,
      klDiv_self, zero_add, hS_tilde_eq, show S_I = _ from rfl, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_klDiv_evalPlanKernel (expectedPlan S_I)),
      lintegral_dirac' _ (measurable_klDiv_evalPlanKernel (expectedPlan S_I)),
      evalPlanKernel_apply, evalPlanKernel_apply]
    have hpos1 : 0 < klDiv (π₁ : Measure (Fin 2 × Fin 2)) (expectedPlan S_I) :=
      pos_iff_ne_zero.mpr (mt klDiv_eq_zero_iff.mp hne1)
    exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hpos1.ne') le_self_add

/-! ### 2. Discrepancy in Theorem 1(3): `+ 1` shift from `exp(-1)` in `paperNormalizer` -/

/-- Counterexample showing `paperDualObjective` strictly exceeds the primal minimum by `+ 1` on a
Slater-feasible `Fin 2 × Fin 2` HFPD-OT instance,
while `repairedDualObjective` attains the primal minimum with zero duality gap. -/
theorem errata_paperDualObjective_strict_gap :
    ∃ (μ₀ : Measure (Fin 2)) (ν₀ : Measure (Fin 2)) (π_I : Measure (Fin 2 × Fin 2))
      (S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2)))
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀)
      (_ : IsProbabilityMeasure π_I) (_ : IsProbabilityMeasure S_I)
      (lam_opt : Fin 2 → ℝ≥0),
      let S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
      IsFeasibleHyperprior S_opt μ₀ ν₀ 1 1 ∧
        IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
          {S | IsFeasibleHyperprior S μ₀ ν₀ 1 1})
          (hfpdPrimalObjective S_opt π_I S_I) ∧
        IsGreatest (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ 1 1))
          (hfpdPrimalObjective S_opt π_I S_I).toReal ∧
        IsGreatest (Set.range (paperDualObjective S_I π_I μ₀ ν₀ 1 1))
          ((hfpdPrimalObjective S_opt π_I S_I).toReal + 1) ∧
        (hfpdPrimalObjective S_opt π_I S_I).toReal <
          paperDualObjective S_I π_I μ₀ ν₀ 1 1 lam_opt := by
  obtain ⟨μ₀, ν₀, π_I, S_I, hμ, hν, hπ, hS, _, _, hslater, hR⟩ :=
    exists_nondegenerate_hfpd_witness
  obtain ⟨lam_opt, hfeas, hleast, hrep, hpap, hcs0, hcs1⟩ := hfpd_strong_duality hslater hR
  refine ⟨μ₀, ν₀, π_I, S_I, hμ, hν, hπ, hS, lam_opt, hfeas, hleast, hrep, hpap, ?_⟩
  obtain ⟨S₀, hS₀, hfin₀⟩ := hslater
  have hZ := gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀ lam_opt
  let _ := isProbabilityMeasure_gibbsHyperprior hZ (lam := lam_opt)
  have hfin_opt : hfpdPrimalObjective (gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt) π_I S_I ≠ ∞ :=
    ne_top_of_le_ne_top hfin₀ (hleast.2 ⟨S₀, hS₀.isFeasibleHyperprior, rfl⟩)
  have heq : (hfpdPrimalObjective (gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt) π_I S_I).toReal =
      repairedDualObjective S_I π_I μ₀ ν₀ 1 1 lam_opt := by
    rw [toReal_hfpdPrimalObjective_eq_repairedDualObjective_add hfeas hfin_opt hZ, klDiv_self,
      ENNReal.toReal_zero, hcs0, hcs1]
    ring
  rw [paperDualObjective_eq_repairedDualObjective_add_one hZ, ← heq]
  linarith

/-! ### 3. Discrepancy in dual attainment at boundary `η = ζ = 0` -/

/-- Counterexample showing dual attainment (`\max (D)` in `\label{eq:optKant}`, `main.tex` lines
413–415) can fail at the boundary `η = ζ = 0`: on `Fin 2 × Fin 2` with `μ₀ = ν₀ = unifFin2Errata`,
`π_I = unifFin2Errata.prod unifFin2Errata`, and `S_I = 2⁻¹ • δ_{π_I} + 2⁻¹ • δ_{δ_{(0,0)}}`,
the unique feasible hyperprior with finite primal objective is `S_opt = δ_{π_I}` (with optimal
value `log 2`), `sup_λ repairedDualObjective = log 2`, and yet
`repairedDualObjective ... lam < log 2` (and `paperDualObjective ... lam < log 2 + 1`) strictly
for every `lam : Fin 2 → ℝ≥0`. -/
theorem errata_boundary_dual_unattained :
    ∃ (μ₀ : Measure (Fin 2)) (ν₀ : Measure (Fin 2)) (π_I : Measure (Fin 2 × Fin 2))
      (S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2)))
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀)
      (_ : IsProbabilityMeasure π_I) (_ : IsProbabilityMeasure S_I)
      (S_opt : Measure (ProbabilityMeasure (Fin 2 × Fin 2))),
      IsFeasibleHyperprior S_opt μ₀ ν₀ 0 0 ∧
        hfpdPrimalObjective S_opt π_I S_I ≠ ∞ ∧
        IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
          {S | IsFeasibleHyperprior S μ₀ ν₀ 0 0})
          (hfpdPrimalObjective S_opt π_I S_I) ∧
        IsLUB (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ 0 0))
          (hfpdPrimalObjective S_opt π_I S_I).toReal ∧
        (∀ lam : Fin 2 → ℝ≥0,
          repairedDualObjective S_I π_I μ₀ ν₀ 0 0 lam <
            (hfpdPrimalObjective S_opt π_I S_I).toReal) ∧
        (∀ lam : Fin 2 → ℝ≥0,
          paperDualObjective S_I π_I μ₀ ν₀ 0 0 lam <
            (hfpdPrimalObjective S_opt π_I S_I).toReal + 1) := by
  let π_I : Measure (Fin 2 × Fin 2) := unifFin2Errata.prod unifFin2Errata
  let π₀ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨π_I, inferInstance⟩
  let π₁ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨Measure.dirac (0, 0), inferInstance⟩
  have hm_sing : MeasurableSingletonClass (ProbabilityMeasure (Fin 2 × Fin 2)) :=
    ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
  have hne_π : π₀ ≠ π₁ := fun h ↦ by
    have h0 := congrArg (fun (π : ProbabilityMeasure (Fin 2 × Fin 2)) ↦
      (π : Measure (Fin 2 × Fin 2)) {(0, 0)}) h
    have hv0 : (π₀ : Measure (Fin 2 × Fin 2)) {(0, 0)} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp [π₀, π_I, prod_unifFin2Errata_singleton]
    have hv1 : (π₁ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1 := by simp [π₁]
    rw [hv0, hv1] at h0
    have hne41 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 1 := by exact_mod_cast (by norm_num : (4⁻¹ : ℝ≥0) ≠ 1)
    exact hne41 h0
  let S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac π₀ + (2⁻¹ : ℝ≥0) • Measure.dirac π₁
  have hSI_prob : IsProbabilityMeasure S_I := ⟨by
    simp only [S_I, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
      half_add_half_ennreal_errata]⟩
  let _ : IsProbabilityMeasure S_I := hSI_prob
  let S_opt : Measure (ProbabilityMeasure (Fin 2 × Fin 2)) := Measure.dirac π₀
  have hS_opt_feas : IsFeasibleHyperprior S_opt unifFin2Errata unifFin2Errata 0 0 := by
    let uPM : ProbabilityMeasure (Fin 2) := ⟨unifFin2Errata, inferInstance⟩
    have heq : π₀ = uPM.prod uPM := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_prod]; rfl
    rw [show S_opt = Measure.dirac π₀ from rfl, heq]
    exact isFeasibleHyperprior_dirac_prod uPM uPM le_rfl le_rfl
  have hkl_S_opt : klDiv S_opt S_I = ENNReal.ofReal (Real.log 2) := by
    rw [show S_opt = Measure.dirac π₀ from rfl, show S_I = _ from rfl,
      klDiv_dirac_midpoint_of_ne hne_π]
  have hobj_opt : hfpdPrimalObjective S_opt π_I S_I = ENNReal.ofReal (Real.log 2) := by
    rw [hfpdPrimalObjective_eq_klDiv_add_lintegral, hkl_S_opt, show S_opt = _ from rfl,
      lintegral_dirac' _ (measurable_klDiv_evalPlanKernel π_I), evalPlanKernel_apply,
      show (π₀ : Measure (Fin 2 × Fin 2)) = π_I from rfl, klDiv_self, add_zero]
  have hfin_opt : hfpdPrimalObjective S_opt π_I S_I ≠ ∞ := by
    rw [hobj_opt]; exact ENNReal.ofReal_ne_top
  have htoReal_opt : (hfpdPrimalObjective S_opt π_I S_I).toReal = Real.log 2 := by
    rw [hobj_opt, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hleast : IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
      {S | IsFeasibleHyperprior S unifFin2Errata unifFin2Errata 0 0})
      (hfpdPrimalObjective S_opt π_I S_I) := by
    refine ⟨⟨S_opt, hS_opt_feas, rfl⟩, ?_⟩
    rintro _ ⟨S, hS, rfl⟩; dsimp only
    by_cases htop : hfpdPrimalObjective S π_I S_I = ∞
    · simp [htop]
    obtain ⟨hSp, _, _, hR0, _⟩ := isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS
    let _ : IsProbabilityMeasure S := hSp
    have hac : S ≪ S_I := by
      rw [hfpdPrimalObjective_eq_klDiv_add_lintegral] at htop
      exact (klDiv_ne_top_iff.mp fun ht ↦ htop (by rw [ht, top_add])).1
    have hsupp_pair : S ({π₀, π₁}ᶜ) = 0 := by
      refine hac ?_
      have hm_compl : MeasurableSet (({π₀, π₁} : Set (ProbabilityMeasure (Fin 2 × Fin 2)))ᶜ) :=
        (measurableSet_singleton π₀ |>.union (measurableSet_singleton π₁)).compl
      have h0 : π₀ ∉ ({π₀, π₁} : Set _)ᶜ := by simp
      have h1 : π₁ ∉ ({π₀, π₁} : Set _)ᶜ := by simp
      simp [S_I, add_apply, smul_apply, Measure.dirac_apply' _ hm_compl, h0, h1]
    have hπ₁_null : S {π₁} = 0 := by
      have h1 : ∫⁻ π, marginalKLRiskExtended unifFin2Errata unifFin2Errata π 0 ∂S = 0 :=
        nonpos_iff_eq_zero.mp (by simpa using hR0)
      have hae1 := (lintegral_eq_zero_iff (measurable_marginalKLRiskExtended unifFin2Errata
        unifFin2Errata 0)).mp h1
      have hsub : ({π₁} : Set (ProbabilityMeasure (Fin 2 × Fin 2))) ⊆
          {π | marginalKLRiskExtended unifFin2Errata unifFin2Errata π 0 ≠ 0} := by
        intro π hπ
        change marginalKLRiskExtended unifFin2Errata unifFin2Errata π 0 ≠ 0
        rw [mem_singleton_iff.mp hπ, marginalKLRiskExtended_zero]
        have hm : (π₁ : Measure (Fin 2 × Fin 2)).map Prod.fst = Measure.dirac (0 : Fin 2) := by
          ext s hs; rw [Measure.map_apply measurable_fst hs]
          by_cases h0 : (0 : Fin 2) ∈ s <;> simp [π₁, h0]
        rw [hm]
        intro hkl0
        have heq := klDiv_eq_zero_iff.mp hkl0
        have h0 := congrArg (fun μ ↦ μ {(1 : Fin 2)}) heq
        simp only [Measure.dirac_apply, unifFin2Errata_singleton] at h0
        have hnd : ({(1 : Fin 2)} : Set (Fin 2)).indicator 1 (0 : Fin 2) = 0 :=
          Set.indicator_of_notMem (by decide) 1
        have hval0 : (0 : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simpa [hnd] using h0
        have hne0 : (0 : ℝ≥0∞) ≠ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast (by norm_num : (0 : ℝ≥0) ≠ 2⁻¹)
        exact hne0 hval0
      exact measure_mono_null hsub (ae_iff.mp hae1)
    have hS_eq : S = S_opt := by
      have hm₀ : MeasurableSet ({π₀} : Set (ProbabilityMeasure (Fin 2 × Fin 2))) :=
        measurableSet_singleton π₀
      have hS_π₀ : S {π₀} = 1 := by
        have hmU : MeasurableSet (({π₀} : Set _) ∪ {π₁}) :=
          hm₀.union (measurableSet_singleton π₁)
        have hun : S ({π₀} ∪ {π₁}) = 1 := by
          have hadd := measure_add_measure_compl hmU (μ := S)
          have hc : ({π₀} ∪ {π₁})ᶜ = ({π₀, π₁} : Set _)ᶜ := by
            ext π; simp [or_comm]
          rw [hc, hsupp_pair, add_zero, measure_univ] at hadd
          exact hadd
        have hdis : Disjoint ({π₀} : Set _) {π₁} := Set.disjoint_singleton.mpr hne_π
        rw [measure_union hdis (measurableSet_singleton π₁), hπ₁_null, add_zero] at hun
        exact hun
      ext A hAm
      rw [Measure.dirac_apply' _ hAm]
      by_cases hmem : π₀ ∈ A
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        exact le_antisymm prob_le_one (hS_π₀ ▸ measure_mono (Set.singleton_subset_iff.mpr hmem))
      · rw [Set.indicator_of_notMem hmem]
        have hsubA : A ⊆ {π₀}ᶜ := Set.subset_compl_singleton_iff.mpr hmem
        have hcompl : S {π₀}ᶜ = 0 := by
          have hadd := measure_add_measure_compl hm₀ (μ := S)
          rw [hS_π₀, measure_univ] at hadd
          have hadd' : (1 : ℝ≥0∞) + S {π₀}ᶜ = 1 + 0 := by simpa using hadd
          exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'
        exact le_antisymm ((measure_mono hsubA).trans hcompl.le) (by simp)
    rw [hS_eq]
  have hZ_exact : ∀ lam : Fin 2 → ℝ≥0,
      gibbsPartitionIntegral S_I π_I unifFin2Errata unifFin2Errata lam =
        1 / 2 + (1 / 8) * Real.exp (-(((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2)) := by
    intro lam
    have hE0 : gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π₀ = 0 := by
      rw [gibbsEnergyExtended_def, evalPlanKernel_apply,
        show (π₀ : Measure (Fin 2 × Fin 2)) = π_I from rfl, klDiv_self, zero_add]
      have hm0 : marginalKLRiskExtended unifFin2Errata unifFin2Errata π₀ 0 = 0 := by
        rw [marginalKLRiskExtended_zero]
        have hfst : π_I.map Prod.fst = unifFin2Errata := by
          change (unifFin2Errata.prod unifFin2Errata).map Prod.fst = unifFin2Errata
          rw [← Measure.fst, Measure.fst_prod]
        rw [show (π₀ : Measure (Fin 2 × Fin 2)) = π_I from rfl, hfst, klDiv_self]
      have hm1 : marginalKLRiskExtended unifFin2Errata unifFin2Errata π₀ 1 = 0 := by
        rw [marginalKLRiskExtended_one]
        have hsnd : π_I.map Prod.snd = unifFin2Errata := by
          change (unifFin2Errata.prod unifFin2Errata).map Prod.snd = unifFin2Errata
          rw [← Measure.snd, Measure.snd_prod]
        rw [show (π₀ : Measure (Fin 2 × Fin 2)) = π_I from rfl, hsnd, klDiv_self]
      rw [hm0, hm1, mul_zero, mul_zero, add_zero]
    have hne_πI : ∀ z : Fin 2 × Fin 2, π_I {z} ≠ 0 := fun z ↦ by
      rw [show π_I = _ from rfl, prod_unifFin2Errata_singleton]
      exact_mod_cast (by norm_num : (4⁻¹ : ℝ≥0) ≠ 0)
    have hne_u : ∀ x : Fin 2, unifFin2Errata {x} ≠ 0 := fun x ↦ by
      rw [unifFin2Errata_singleton]; exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0)
    have hkl₁_joint : klDiv (evalPlanKernel π₁) π_I = ENNReal.ofReal (Real.log 4) := by
      rw [evalPlanKernel_apply, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne_πI,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : (π₁ : Measure (Fin 2 × Fin 2)).real {(0, 0)} = 1 := by simp [π₁, Measure.real]
      have h01 : (π₁ : Measure (Fin 2 × Fin 2)).real {(0, 1)} = 0 := by simp [π₁, Measure.real]
      have h10 : (π₁ : Measure (Fin 2 × Fin 2)).real {(1, 0)} = 0 := by simp [π₁, Measure.real]
      have h11 : (π₁ : Measure (Fin 2 × Fin 2)).real {(1, 1)} = 0 := by simp [π₁, Measure.real]
      have hp00 : π_I.real {(0, 0)} = 1 / 4 := by
        rw [Measure.real, show π_I = _ from rfl, prod_unifFin2Errata_singleton]; norm_num
      rw [h00, h01, h10, h11, hp00]
      simp only [zero_mul, add_zero, one_mul, one_div, Real.log_inv, neg_neg, Fin.isValue]
      congr 1; norm_num
    have hkl₁_fst : (π₁ : Measure (Fin 2 × Fin 2)).map Prod.fst = Measure.dirac 0 := by
      ext s hs; rw [Measure.map_apply measurable_fst hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> simp [π₁, h0]
    have hkl₁_snd : (π₁ : Measure (Fin 2 × Fin 2)).map Prod.snd = Measure.dirac 0 := by
      ext s hs; rw [Measure.map_apply measurable_snd hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> simp [π₁, h0]
    have hm₁_0 : marginalKLRiskExtended unifFin2Errata unifFin2Errata π₁ 0 =
        ENNReal.ofReal (Real.log 2) := by
      rw [marginalKLRiskExtended_zero, hkl₁_fst, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne_u,
        Fin.sum_univ_two]
      norm_num [Measure.real, unifFin2Errata_singleton]
    have hm₁_1 : marginalKLRiskExtended unifFin2Errata unifFin2Errata π₁ 1 =
        ENNReal.ofReal (Real.log 2) := by
      rw [marginalKLRiskExtended_one, hkl₁_snd, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne_u,
        Fin.sum_univ_two]
      norm_num [Measure.real, unifFin2Errata_singleton]
    have hE1 : gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π₁ =
        ENNReal.ofReal (Real.log 4 + ((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2) := by
      rw [gibbsEnergyExtended_def, hkl₁_joint, hm₁_0, hm₁_1,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_add (Real.log_nonneg (by norm_num))
          (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg (by norm_num))),
        ← ENNReal.ofReal_add (add_nonneg (Real.log_nonneg (by norm_num))
          (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg (by norm_num))))
          (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg (by norm_num)))]
      congr 1; ring
    have hb0 :
        boltzmannWeight (gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π₀) = 1 := by
      rw [hE0, boltzmannWeight_zero]
    have hb1 : boltzmannWeight (gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π₁) =
        (1 / 4) * Real.exp (-(((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2)) := by
      rw [hE1, boltzmannWeight_ofReal (add_nonneg (Real.log_nonneg (by norm_num))
        (mul_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
          (Real.log_nonneg (by norm_num)))), neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (by norm_num)]
      ring
    have hm_bw : Measurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π) :=
      measurable_gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam
    have h_sbw : StronglyMeasurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π)) :=
      (measurable_boltzmannWeight.comp hm_bw).stronglyMeasurable
    have hi₀ : Integrable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π))
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₀) :=
      (integrable_boltzmannWeight_comp hm_bw).smul_measure (ENNReal.coe_ne_top (r := (2⁻¹ : ℝ≥0)))
    have hi₁ : Integrable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
        boltzmannWeight (gibbsEnergyExtended π_I unifFin2Errata unifFin2Errata lam π))
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₁) :=
      (integrable_boltzmannWeight_comp hm_bw).smul_measure (ENNReal.coe_ne_top (r := (2⁻¹ : ℝ≥0)))
    have hsi_rw : S_I = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₀ +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac π₁ := rfl
    rw [gibbsPartitionIntegral_def, hsi_rw, integral_add_measure hi₀ hi₁,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ π₀ h_sbw, integral_dirac' _ π₁ h_sbw, hb0, hb1]
    simp only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
    ring
  have hstrict : ∀ lam : Fin 2 → ℝ≥0,
      repairedDualObjective S_I π_I unifFin2Errata unifFin2Errata 0 0 lam < Real.log 2 := by
    intro lam
    rw [repairedDualObjective_def, hZ_exact lam, mul_zero, mul_zero, add_zero, sub_zero,
      ← Real.log_inv]
    have htwo : (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
    rw [htwo]
    have hgt : (1 / 2 : ℝ) <
        1 / 2 + (1 / 8) * Real.exp (-(((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2)) := by
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 8)
        (Real.exp_pos (-(((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2)))]
    have hlog := Real.log_lt_log (by positivity) hgt
    have hneg :
        -Real.log (1 / 2 + (1 / 8) * Real.exp (-(((lam 0 : ℝ) + (lam 1 : ℝ)) * Real.log 2))) <
        -Real.log (1 / 2 : ℝ) := neg_lt_neg hlog
    simpa [Real.log_inv] using hneg
  have hlub : IsLUB (Set.range (repairedDualObjective S_I π_I unifFin2Errata unifFin2Errata 0 0))
      (Real.log 2) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨lam, rfl⟩; exact (hstrict lam).le
    · have ht : Tendsto (fun n : ℕ ↦
          repairedDualObjective S_I π_I unifFin2Errata unifFin2Errata 0 0 ![n, 0])
          atTop (𝓝 (Real.log 2)) := by
        have hn : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 0)) atTop atTop := by
          simpa using tendsto_natCast_atTop_atTop (R := ℝ)
        have harg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 0) * Real.log 2) atTop atTop :=
          hn.atTop_mul_const (Real.log_pos one_lt_two)
        have hlim : Tendsto (fun n : ℕ ↦
            -Real.log (1 / 2 + (1 / 8) * Real.exp (-(((n : ℝ) + 0) * Real.log 2))))
            atTop (𝓝 (-Real.log (1 / 2 + (1 / 8) * 0))) := by
          refine ((Real.continuousAt_log (by norm_num)).tendsto.comp ?_).neg
          refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
          exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp harg)
        have heq_f : (fun n : ℕ ↦
            repairedDualObjective S_I π_I unifFin2Errata unifFin2Errata 0 0 ![n, 0]) =
            fun n : ℕ ↦ -Real.log (1 / 2 + (1 / 8) * Real.exp (-(((n : ℝ) + 0) * Real.log 2))) := by
          ext n; rw [repairedDualObjective_def, hZ_exact ![n, 0]]; simp
        rw [heq_f]; simpa [Real.log_inv] using hlim
      exact le_of_tendsto ht (Eventually.of_forall fun n ↦ hb ⟨![n, 0], rfl⟩)
  refine ⟨unifFin2Errata, unifFin2Errata, π_I, S_I, inferInstance, inferInstance, inferInstance,
    hSI_prob, S_opt, hS_opt_feas, hfin_opt, hleast, htoReal_opt ▸ hlub,
    fun lam ↦ htoReal_opt ▸ hstrict lam, fun lam ↦ ?_⟩
  have hZpos : 0 < gibbsPartitionIntegral S_I π_I unifFin2Errata unifFin2Errata lam := by
    rw [hZ_exact]; positivity
  rw [paperDualObjective_eq_repairedDualObjective_add_one hZpos, htoReal_opt]
  linarith [hstrict lam]

/-! ### 4. Discrepancy in parametric hyperprior formula -/

/-- Counterexample showing `literalParametricHyperpriorKernel` differs strictly from
`parametricHyperpriorKernel` on `openStdSimplex (Fin 2 × Fin 2)`
(`\label{eq:parametric_hyperprior}`, `main.tex` line 643) whenever `lamI₁ + lam₁ ≠ 0` and
`(rowMarginal π) ≠ μ₀` or `(colMarginal π) ≠ ν₀`. -/
theorem errata_literalParametricHyperpriorKernel_ne :
    ∃ (μ₀ ν₀ : Fin 2 → ℝ) (π_I π : Fin 2 × Fin 2 → ℝ),
      μ₀ ∈ openStdSimplex (Fin 2) ∧ ν₀ ∈ openStdSimplex (Fin 2) ∧
        π_I ∈ openStdSimplex (Fin 2 × Fin 2) ∧ π ∈ openStdSimplex (Fin 2 × Fin 2) ∧
        literalParametricHyperpriorKernel μ₀ ν₀ π_I 1 1 0 0 π ≠
          parametricHyperpriorKernel μ₀ ν₀ π_I 1 1 0 0 π := by
  let μ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ν₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π_I : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let π : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 / 2 else 1 / 6
  have hμ₀ : μ₀ ∈ openStdSimplex (Fin 2) := mem_openStdSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [μ₀], by simp [Fin.sum_univ_two, μ₀]; norm_num⟩
  have hν₀ : ν₀ ∈ openStdSimplex (Fin 2) := mem_openStdSimplex_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [ν₀], by simp [Fin.sum_univ_two, ν₀]; norm_num⟩
  have hπI : π_I ∈ openStdSimplex (Fin 2 × Fin 2) := mem_openStdSimplex_iff.mpr
    ⟨fun _ ↦ by norm_num [π_I], by simp [π_I]⟩
  have hπ : π ∈ openStdSimplex (Fin 2 × Fin 2) := mem_openStdSimplex_iff.mpr
    ⟨fun p ↦ by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num [π],
     by simp [Fintype.sum_prod_type, Fin.sum_univ_two, π]; norm_num⟩
  refine ⟨μ₀, ν₀, π_I, π, hμ₀, hν₀, hπI, hπ, ?_⟩
  rw [literalParametricHyperpriorKernel_eq_scaled hμ₀ hν₀ hπ,
    parametricHyperpriorKernel_eq_gibbs_boltzmann hμ₀ hν₀ hπI hπ,
    parametricHyperpriorKernel_eq_gibbs_boltzmann hμ₀ hν₀ hπI hπ,
    conjugateParametricIdeal_eq_exp_neg_discreteKLDiv hμ₀ hν₀ hπ]
  simp only [Nat.cast_ofNat, mul_one, mul_zero, sub_self, add_zero, zero_mul,
    Real.exp_zero, one_mul, neg_zero]
  intro heq
  have hpos : 0 < Real.exp (-discreteKLDiv π π_I) := Real.exp_pos _
  have hmul_cancel :
      Real.exp (-(2 * discreteKLDiv (rowMarginal π) μ₀ + 2 * discreteKLDiv (colMarginal π) ν₀)) =
        Real.exp (-(discreteKLDiv (rowMarginal π) μ₀ + discreteKLDiv (colMarginal π) ν₀)) := by
    have hl : Real.exp (-discreteKLDiv π π_I) * Real.exp
        (-(2 * discreteKLDiv (rowMarginal π) μ₀ + 2 * discreteKLDiv (colMarginal π) ν₀)) =
        Real.exp (-discreteKLDiv π π_I) * Real.exp (-2 * discreteKLDiv (rowMarginal π) μ₀ -
          2 * discreteKLDiv (colMarginal π) ν₀) := by
      congr 2; ring
    have hr : Real.exp (-discreteKLDiv π π_I) * Real.exp
        (-(discreteKLDiv (rowMarginal π) μ₀ + discreteKLDiv (colMarginal π) ν₀)) =
        Real.exp (-discreteKLDiv π π_I) * Real.exp (-discreteKLDiv (rowMarginal π) μ₀ -
          discreteKLDiv (colMarginal π) ν₀) := by
      congr 2; ring
    have h1 : Real.exp (-discreteKLDiv π π_I) *
        Real.exp (-(2 * discreteKLDiv (rowMarginal π) μ₀ + 2 * discreteKLDiv (colMarginal π) ν₀)) =
        Real.exp (-discreteKLDiv π π_I) *
        Real.exp (-(discreteKLDiv (rowMarginal π) μ₀ + discreteKLDiv (colMarginal π) ν₀)) := by
      rw [hl, hr]; simpa [neg_one_mul] using heq
    exact mul_left_cancel₀ hpos.ne' h1
  have hkl_sum :
      discreteKLDiv (rowMarginal π) μ₀ + discreteKLDiv (colMarginal π) ν₀ = 0 := by
    have hinj := Real.exp_injective hmul_cancel; linarith
  have hrow0 : discreteKLDiv (rowMarginal π) μ₀ = 0 := by
    have hr := discreteKLDiv_nonneg
      (fun i ↦ (mem_openStdSimplex_iff.mp (rowMarginal_mem_openStdSimplex hπ)).1 i |>.le)
      (fun i ↦ (mem_openStdSimplex_iff.mp hμ₀).1 i |>.le)
      (mem_openStdSimplex_iff.mp (rowMarginal_mem_openStdSimplex hπ)).2
      (mem_openStdSimplex_iff.mp hμ₀).2
      (fun i hi ↦ absurd hi ((mem_openStdSimplex_iff.mp hμ₀).1 i).ne')
    have hc := discreteKLDiv_nonneg
      (fun j ↦ (mem_openStdSimplex_iff.mp (colMarginal_mem_openStdSimplex hπ)).1 j |>.le)
      (fun j ↦ (mem_openStdSimplex_iff.mp hν₀).1 j |>.le)
      (mem_openStdSimplex_iff.mp (colMarginal_mem_openStdSimplex hπ)).2
      (mem_openStdSimplex_iff.mp hν₀).2
      (fun j hj ↦ absurd hj ((mem_openStdSimplex_iff.mp hν₀).1 j).ne')
    linarith
  have hrm_val0 : rowMarginal π 0 = 2 / 3 := by
    simp only [rowMarginal_apply, Fin.sum_univ_two, π]; norm_num
  have hrm_val1 : rowMarginal π 1 = 1 / 3 := by
    simp only [rowMarginal_apply, Fin.sum_univ_two, π]; norm_num
  have hμ₀0 : μ₀ 0 = 1 / 2 := by simp [μ₀]
  have hμ₀1 : μ₀ 1 = 1 / 2 := by simp [μ₀]
  rw [discreteKLDiv_eq_sum, Fin.sum_univ_two, hrm_val0, hrm_val1, hμ₀0, hμ₀1] at hrow0
  have heq_log : (2 / 3 : ℝ) * Real.log (4 / 3) + (1 / 3 : ℝ) * Real.log (2 / 3) = 0 := by
    have h43 : (2 / 3 : ℝ) / (1 / 2 : ℝ) = 4 / 3 := by norm_num
    have h23 : (1 / 3 : ℝ) / (1 / 2 : ℝ) = 2 / 3 := by norm_num
    rwa [h43, h23] at hrow0
  have hstrict : (0 : ℝ) < (2 / 3 : ℝ) * Real.log (4 / 3) + (1 / 3 : ℝ) * Real.log (2 / 3) := by
    have hpos_val : Real.log ((4 / 3 : ℝ) ^ (2 : ℕ) * (2 / 3 : ℝ)) = Real.log (32 / 27) := by
      congr 1; norm_num
    have hcomb : (2 / 3 : ℝ) * Real.log (4 / 3) + (1 / 3 : ℝ) * Real.log (2 / 3) =
        (1 / 3 : ℝ) * Real.log (32 / 27) := by
      rw [← hpos_val, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; ring
    rw [hcomb]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  linarith

/-! ### 5. Discrepancy in two-gradient line search (`\label{eq:line_search}` vs line 825) -/

/-- Counterexample in `ℝ²` showing that the equal-value equation `q(lam_t + ρ d) = q(lam_t)`
(`main.tex` line 825) has nonzero root `ρ = 2` giving zero decrease, whereas the optimal step
size `ρ^* = 1` strictly decreases `quadraticModel`. -/
theorem errata_quadratic_line_search_equal_value_root :
    let lam_t : Fin 2 → ℝ := ![0, 0]
    let g₀ : Fin 2 → ℝ := ![-1, 0]
    let d : Fin 2 → ℝ := ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let c : ℝ := 1 / 2
    let ρ_star := quadraticStepSize d g₀ (twoGradCurvature d (quadraticModelGrad lam_t g₀ A lam_t)
      (quadraticModelGrad lam_t g₀ A (lam_t + d)))
    ρ_star = 1 ∧
      quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) = 0 ∧
      quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) < quadraticModel c lam_t g₀ A lam_t ∧
      quadraticModel c lam_t g₀ A (lam_t + (2 : ℝ) • d) = quadraticModel c lam_t g₀ A lam_t ∧
      quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) ≠
        quadraticModel c lam_t g₀ A (lam_t + (2 : ℝ) • d) := by
  intro lam_t g₀ d A c ρ_star
  have hcurv : d ⬝ᵥ (Matrix.mulVec A d) = 1 := by
    simp [d, A, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hdg : d ⬝ᵥ g₀ = -1 := by simp [d, g₀, dotProduct, Fin.sum_univ_two]
  have hρ : ρ_star = 1 := by
    dsimp only [ρ_star]; rw [twoGradCurvature_quadraticModelGrad_eq, quadraticStepSize_def, hcurv,
      hdg]; norm_num
  have hbase : quadraticModel c lam_t g₀ A lam_t = 1 / 2 := by simp [quadraticModel_def, c]
  have hopt : quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) = 0 := by
    rw [hρ, (hasDerivAt_quadraticModel_ray c lam_t g₀ d A 1).1, hcurv, hdg]; dsimp [c]; norm_num
  have h2 : quadraticModel c lam_t g₀ A (lam_t + (2 : ℝ) • d) = 1 / 2 := by
    rw [(hasDerivAt_quadraticModel_ray c lam_t g₀ d A 2).1, hcurv, hdg]; dsimp [c]; norm_num
  refine ⟨hρ, hopt, by linarith, by rw [h2, hbase], by linarith⟩

/-! ### 6. Discrepancy in deterministic OT contract bound -/

/-- Counterexample showing `c_{i₀, j₀} > KD₂²(μ₀, ν₀)` (`\label{eq:assymetric_burden_ot}`,
`main.tex` line 1057) cannot hold for any contract `(i₀, j₀)` of a deterministic optimal coupling
`π₀`: for every nonnegative cost `C : Fin m × Fin n → ℝ≥0` and optimal coupling `π₀`,
`contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ ≤ discreteKantorovichCost C μ₀ ν₀`. -/
theorem errata_deterministic_ot_contract_cost_le {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    {μ₀ : Measure (Fin m)} {ν₀ : Measure (Fin n)} {π₀ : ProbabilityMeasure (Fin m × Fin n)}
    (hopt : TauCeti.IsOptimalCoupling (fun z ↦ (C z : ℝ≥0∞))
      (π₀ : Measure (Fin m × Fin n)) μ₀ ν₀) (ij : Fin m × Fin n) :
    ¬ discreteKantorovichCost C μ₀ ν₀ <
      contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ :=
  not_lt.mpr (contractMarginalCost_le_discreteKantorovichCost C hopt ij)

/-! ### 7. Discrepancies in Appendix Fenchel–Rockafellar theorem & `g₀*` formula -/

private lemma dual_apply_eq_eval_one (x : WeakDual ℝ ℝ) (u : ℝ) : x u = u * x 1 := by
  have heq : x u = u • x 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  simpa [smul_eq_mul] using heq

private lemma weakDual_zero_apply (u : ℝ) : (0 : WeakDual ℝ ℝ) u = 0 := by
  change (0 : StrongDual ℝ ℝ) u = 0
  simp

private lemma weakDual_add_smul_apply (x y : WeakDual ℝ ℝ) (a b u : ℝ) :
    (a • x + b • y) u = a * x u + b * y u := by
  change ((a • StrongDual.toWeakDual.symm x +
    b • StrongDual.toWeakDual.symm y : StrongDual ℝ ℝ) u) = _
  simp [add_apply, smul_apply, smul_eq_mul]

/-- Counterexample on `ℝ` showing that continuity of `f*` at `Ostar y₀` guarantees primal
attainment equal to the dual infimum `0`, whereas the dual infimum on `ℝ` is strictly unattained
(`\label{theo:fenchel_rockaff}`, `main.tex` lines 1205–1212). -/
theorem errata_fenchel_rockafellar_dual_unattained :
    ∃ (f g : WeakDual ℝ ℝ → EReal)
      (_ : TauCeti.IsProper f) (_ : TauCeti.IsProper g)
      (_ : Convex ℝ {p : WeakDual ℝ ℝ × ℝ | f p.1 ≤ p.2})
      (_ : Convex ℝ {q : WeakDual ℝ ℝ × ℝ | g q.1 ≤ q.2})
      (_ : LowerSemicontinuous f) (_ : LowerSemicontinuous g),
      (∃ y₀ : ℝ,
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y₀ ≠ ⊤ ∧
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
          (ContinuousLinearMap.id ℝ ℝ y₀) ≠ ⊤ ∧
        ContinuousAt (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f)
          (ContinuousLinearMap.id ℝ ℝ y₀)) ∧
      IsGreatest
        (Set.range fun x : WeakDual ℝ ℝ ↦
          -f (-x) - g (weakDualAdjointCLM (ContinuousLinearMap.id ℝ ℝ) x)) 0 ∧
      (⨅ y : ℝ, (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
          (ContinuousLinearMap.id ℝ ℝ y) +
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y)) = 0 ∧
      ∀ y : ℝ, (0 : EReal) <
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
          (ContinuousLinearMap.id ℝ ℝ y) +
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y := by
  let fstar_base : ℝ → EReal := fun u ↦ (Real.exp u : EReal)
  let f : WeakDual ℝ ℝ → EReal :=
    TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ).flip fstar_base
  let g : WeakDual ℝ ℝ → EReal := fun w ↦ if 0 ≤ w 1 then 0 else ⊤
  have hfstar_conv : Convex ℝ {p : ℝ × ℝ | fstar_base p.1 ≤ p.2} := by
    have heq : fstar_base = fun u : ℝ ↦
        if u ∈ (Set.univ : Set ℝ) then ((Real.exp u : ℝ) : EReal) else ⊤ :=
      funext fun u ↦ by simp [fstar_base]
    rw [heq, ← TauCeti.convexOn_iff_convex_epigraph_ite]
    exact convexOn_exp
  have hfstar_lsc : LowerSemicontinuous fstar_base :=
    (continuous_coe_real_ereal.comp Real.continuous_exp).lowerSemicontinuous
  have hfstar_bot : ∀ u, fstar_base u ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf_biconj :
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f = fstar_base :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_weakDualPairing_eq
      hfstar_conv hfstar_lsc hfstar_bot
  have hf_conv : Convex ℝ {p : WeakDual ℝ ℝ × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate _ fstar_base
  have hf_lsc : LowerSemicontinuous f :=
    TauCeti.lowerSemicontinuous_fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ).flip
      TauCeti.continuous_weakDualPairing_flip fstar_base
  have hf_bot : ∀ x, f x ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ (x := (0 : ℝ)) (EReal.coe_ne_top _)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [TauCeti.weakDualPairing_flip_apply, weakDual_zero_apply]
      simp only [EReal.coe_zero, zero_sub, fstar_base, ← EReal.coe_neg]
      exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (Real.exp_pos u).le)
    · refine le_of_forall_lt fun c hc ↦ ?_
      induction c with
      | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe (-Real.exp 0)) (by
          simpa [fstar_base] using le_iSup (fun u : ℝ ↦
            ((TauCeti.weakDualPairing ℝ ℝ).flip u 0 : EReal) - fstar_base u) 0)
      | top => exact absurd hc not_top_lt
      | coe r =>
        have hr : r < 0 := EReal.coe_lt_coe_iff.mp hc
        let u : ℝ := Real.log (-r / 2)
        have hu_pos : 0 < -r / 2 := by linarith
        have hexp : Real.exp u = -r / 2 := Real.exp_log hu_pos
        have hlt : (r : EReal) <
            ((TauCeti.weakDualPairing ℝ ℝ).flip u 0 : EReal) - fstar_base u := by
          rw [TauCeti.weakDualPairing_flip_apply, weakDual_zero_apply]
          simp only [EReal.coe_zero, zero_sub, fstar_base, hexp, ← EReal.coe_neg,
            EReal.coe_lt_coe_iff]
          linarith
        exact hlt.trans_le (le_iSup (fun v : ℝ ↦
          ((TauCeti.weakDualPairing ℝ ℝ).flip v 0 : EReal) - fstar_base v) u)
  have hf_prop : TauCeti.IsProper f := by
    rw [TauCeti.isProper_iff]; exact ⟨hf_bot, 0, by rw [hf0]; exact EReal.coe_ne_top 0⟩
  have hg_conv : Convex ℝ {q : WeakDual ℝ ℝ × ℝ | g q.1 ≤ q.2} := by
    rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    change g x ≤ r at hxr; change g y ≤ s at hys
    change g (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
    dsimp only [g] at hxr hys ⊢
    by_cases hx : 0 ≤ x 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hxr
      by_cases hy : 0 ≤ y 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hys
        have hxy : 0 ≤ (a • x + b • y) 1 := by
          rw [weakDual_add_smul_apply]; positivity
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
        exact EReal.coe_nonneg.mpr (by
          have hr : 0 ≤ r := EReal.coe_nonneg.mp hxr
          have hs : 0 ≤ s := EReal.coe_nonneg.mp hys
          positivity)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy] at hys
        exact absurd (top_le_iff.mp hys) (EReal.coe_ne_top s)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hxr
      exact absurd (top_le_iff.mp hxr) (EReal.coe_ne_top r)
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    have hcl : IsClosed {w : WeakDual ℝ ℝ | (0 : ℝ) ≤ w 1} :=
      isClosed_Ici.preimage (WeakDual.eval_continuous 1)
    induction y with
    | bot =>
      have hset : g ⁻¹' Set.Iic ⊥ = (∅ : Set (WeakDual ℝ ℝ)) := by
        ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        dsimp only [g]; split_ifs <;> simp
      rw [hset]; exact isClosed_empty
    | top =>
      have hset : g ⁻¹' Set.Iic ⊤ = Set.univ := by ext w; simp
      rw [hset]; exact isClosed_univ
    | coe r =>
      by_cases hr : 0 ≤ r
      · have hset : g ⁻¹' Set.Iic (r : EReal) = {w : WeakDual ℝ ℝ | (0 : ℝ) ≤ w 1} := by
          ext w; dsimp only [g]; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
          split_ifs with hw
          · exact ⟨fun _ ↦ hw, fun _ ↦ EReal.coe_nonneg.mpr hr⟩
          · exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top r), fun h ↦ absurd h hw⟩
        rw [hset]; exact hcl
      · have hset : g ⁻¹' Set.Iic (r : EReal) = (∅ : Set (WeakDual ℝ ℝ)) := by
          ext w; dsimp only [g]
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
          split_ifs
          · exact not_le.mpr (EReal.coe_neg'.mpr (lt_of_not_ge hr))
          · simp
        rw [hset]; exact isClosed_empty
  have hg_prop : TauCeti.IsProper g := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun w ↦ by dsimp only [g]; split_ifs <;> simp, 0, ?_⟩
    have h0le : (0 : ℝ) ≤ (0 : WeakDual ℝ ℝ) 1 := by rw [weakDual_zero_apply]
    change g 0 ≠ ⊤
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0le h]
    exact EReal.coe_ne_top 0
  have hgstar_eq (y : ℝ) :
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y =
        if y ≤ 0 then 0 else ⊤ := by
    rw [TauCeti.fenchelConjugate_apply]
    split_ifs with hy
    · refine le_antisymm (iSup_le fun w ↦ ?_) ?_
      · dsimp only [g]; split_ifs with hw
        · rw [sub_zero, TauCeti.weakDualPairing_apply, dual_apply_eq_eval_one]
          exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hy hw)
        · rw [EReal.sub_top]; exact bot_le
      · have h0 := le_iSup (fun w : WeakDual ℝ ℝ ↦
            (TauCeti.weakDualPairing ℝ ℝ w y : EReal) - g w) 0
        have h0val : ((TauCeti.weakDualPairing ℝ ℝ (0 : WeakDual ℝ ℝ) y : ℝ) : EReal) -
            g (0 : WeakDual ℝ ℝ) = 0 := by
          have h0le : (0 : ℝ) ≤ (0 : WeakDual ℝ ℝ) 1 := by rw [weakDual_zero_apply]
          change _ - (if (0 : ℝ) ≤ (0 : WeakDual ℝ ℝ) 1 then 0 else ⊤) = 0
          rw [map_zero, LinearMap.zero_apply, EReal.coe_zero, zero_sub,
            ite_eq_left_iff.mpr fun h ↦ absurd h0le h, neg_zero]
        exact h0val ▸ h0
    · push Not at hy
      rw [EReal.eq_top_iff_forall_lt]; intro M
      let t : ℝ := max 0 ((M + 1) / y)
      let w : WeakDual ℝ ℝ := StrongDual.toWeakDual (t • ContinuousLinearMap.id ℝ ℝ)
      have hw1 : w 1 = t := by
        change (t • ContinuousLinearMap.id ℝ ℝ) 1 = t
        simp
      have hw0 : 0 ≤ w 1 := hw1 ▸ le_max_left _ _
      have hge : M < TauCeti.weakDualPairing ℝ ℝ w y := by
        rw [TauCeti.weakDualPairing_apply, dual_apply_eq_eval_one, hw1]
        have hm := mul_le_mul_of_nonneg_left (le_max_right 0 ((M + 1) / y)) hy.le
        rw [mul_div_cancel₀ _ hy.ne'] at hm; linarith
      have hsub : g w = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hw0 h
      exact (EReal.coe_lt_coe_iff.mpr hge).trans_le (by
        simpa [hsub] using le_iSup (fun z : WeakDual ℝ ℝ ↦
          (TauCeti.weakDualPairing ℝ ℝ z y : EReal) - g z) w)
  have hqual : ∃ y₀ : ℝ,
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y₀ ≠ ⊤ ∧
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
        (ContinuousLinearMap.id ℝ ℝ y₀) ≠ ⊤ ∧
      ContinuousAt (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f)
        (ContinuousLinearMap.id ℝ ℝ y₀) := by
    refine ⟨0, by rw [hgstar_eq]; simp, by rw [hf_biconj]; exact EReal.coe_ne_top _, ?_⟩
    rw [hf_biconj]; exact (continuous_coe_real_ereal.comp Real.continuous_exp).continuousAt
  have hstrict : ∀ y : ℝ, (0 : EReal) <
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f (ContinuousLinearMap.id ℝ ℝ y) +
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y := fun y ↦ by
    rw [hf_biconj, hgstar_eq]; dsimp [fstar_base]; split_ifs
    · rw [add_zero, EReal.coe_pos]; exact Real.exp_pos y
    · rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.zero_lt_top
  have hiInf : (⨅ y : ℝ, (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
        (ContinuousLinearMap.id ℝ ℝ y) +
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y)) = 0 := by
    refine le_antisymm ?_ (le_iInf fun y ↦ (hstrict y).le)
    refine le_of_forall_gt fun c hc ↦ ?_
    induction c with
    | bot => exact absurd hc not_lt_bot
    | top =>
      refine lt_of_le_of_lt (iInf_le _ 0) ?_
      rw [hf_biconj, hgstar_eq]
      dsimp only [fstar_base, ContinuousLinearMap.id_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), add_zero]
      exact EReal.coe_lt_top (Real.exp 0)
    | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hc
      let y : ℝ := min 0 (Real.log (r / 2))
      have hy0 : y ≤ 0 := min_le_left _ _
      have hy_log : y ≤ Real.log (r / 2) := min_le_right _ _
      have hterm : TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) f
          (ContinuousLinearMap.id ℝ ℝ y) +
          TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ ℝ) g y < (r : EReal) := by
        rw [hf_biconj, hgstar_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, add_zero]
        dsimp only [fstar_base, ContinuousLinearMap.id_apply]
        rw [EReal.coe_lt_coe_iff]
        calc Real.exp y ≤ Real.exp (Real.log (r / 2)) := Real.exp_le_exp.mpr hy_log
          _ = r / 2 := Real.exp_log (half_pos hr)
          _ < r := half_lt_self hr
      exact (iInf_le _ y).trans_lt hterm
  refine ⟨f, g, hf_prop, hg_prop, hf_conv, hg_conv, hf_lsc, hg_lsc, hqual, ?_, hiInf, hstrict⟩
  have hmain := fenchel_rockafellar_weakDual_max_eq_iInf (ContinuousLinearMap.id ℝ ℝ)
    hf_prop hg_prop hf_conv hg_conv hf_lsc hg_lsc hqual
  rwa [hiInf] at hmain

/-- Counterexample showing `g₀*(λ₁, λ₂, λ₃)` differs strictly from `λ₁ η + λ₂ ζ + λ₃` outside
the nonnegative orthant (`main.tex` line 1257) when `η > 0` or `ζ > 0`. -/
theorem errata_box_conjugate_negative_orthant :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator 1 1) ![-1, -1, 0] =
        (0 : EReal) ∧
      TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator 1 1) ![-1, -1, 0] ≠
        (((-1 : ℝ) * 1 + (-1 : ℝ) * 1 + 0 : ℝ) : EReal) := by
  have h := fenchelConjugate_boxConstraintIndicator (η := 1) (ζ := 1) zero_le_one zero_le_one
    ![-1, -1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_one] at h
  norm_num at h
  refine ⟨h, ?_⟩
  rw [h]; exact mt EReal.coe_eq_coe_iff.mp (by norm_num)

end Papers.arxiv_2408_02701
