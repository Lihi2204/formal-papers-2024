module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.GaugeInvariance
public import Papers.arxiv_2401_10981.IrreducibleLoopIntegrals
public import Papers.arxiv_2401_10981.SchwingerRegulators
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Schwinger Proper-Time ILIs and Wu Consistency Relations (Section 3.2.1)

This module formalizes Section 3.2.1 of Padilla and Smith
(`arXiv:2401.10981v1`, lines 521–564): regularized Schwinger proper-time irreducible loop
integrals `\eqref{ILIs1ST}`–`\eqref{ILIs3ST}`, generalized proper-time regulators
`\eqref{176}`–`\eqref{178}`, the small-mass asymptotic limit `\eqref{182}`–`\eqref{183}` and
`\eqref{SPTregs}`, order-1 enhancement at $\alpha = -1$, the digamma evaluation `\eqref{200}` of
$\gamma[\lambda_n]$, the finite-part differences `\eqref{gammaST1}`–`\eqref{gammaST2}`, and the
resulting agreement ($\alpha = 0$) and disagreement ($\alpha = -1$) with Wu's consistency
conditions under standard Lean axioms.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 3.2.1 (`\label{sec:SPT}`, lines 521–564).

## Formalization Notes

None in Section 3.2.1.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

/-! ### 1. Schwinger Proper-Time ILIs and Generalized Regulators -/

section ProperTimeILIs

/-- Euclidean Schwinger proper-time scalar ILI `\eqref{ILIs1ST}` (up to the Wick factor $i$). -/
noncomputable def sptScalarILI (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) : ℝ :=
  (((α + 1).toNat).factorial : ℝ)⁻¹ *
    ∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (2 + α) * (2 * π) ^ (-4 : ℤ) *
      ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))

theorem sptScalarILI_def : sptScalarILI = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) ↦
    (((α + 1).toNat).factorial : ℝ)⁻¹ *
      ∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (2 + α) * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) := by rfl

@[simp] theorem sptScalarILI_apply (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) :
    sptScalarILI α ρ Λ Msq = (((α + 1).toNat).factorial : ℝ)⁻¹ *
      ∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (2 + α) * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) := by rfl

/-- Complex Minkowski-prefactored Schwinger proper-time scalar ILI `\eqref{ILIs1ST}`. -/
noncomputable def sptWickScalarILI (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) : ℂ :=
  Complex.I * (sptScalarILI α ρ Λ Msq : ℂ)

theorem sptWickScalarILI_def : sptWickScalarILI = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) ↦
    Complex.I * (sptScalarILI α ρ Λ Msq : ℂ) := by rfl

@[simp] theorem sptWickScalarILI_apply (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) :
    sptWickScalarILI α ρ Λ Msq = Complex.I * (sptScalarILI α ρ Λ Msq : ℂ) := by rfl

/-- Complex Wick-rotated rank-2 Schwinger proper-time tensor ILI `\eqref{ILIs2ST}`. -/
noncomputable def sptWickTensorILI2 (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) : ℂ :=
  (((α + 2).toNat.factorial : ℝ)⁻¹ : ℂ) *
    ∫ τ in Ioi (0 : ℝ), ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (3 + α) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
      ∫ k : EuclideanSpace ℝ (Fin 4), wickMomentum μ k * wickMomentum ν k *
        ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)

theorem sptWickTensorILI2_def :
    sptWickTensorILI2 = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) ↦
      (((α + 2).toNat.factorial : ℝ)⁻¹ : ℂ) *
        ∫ τ in Ioi (0 : ℝ), ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (3 + α) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
          ∫ k : EuclideanSpace ℝ (Fin 4), wickMomentum μ k * wickMomentum ν k *
            ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ) := by rfl

/-- Rank-2 Schwinger proper-time tensor ILI `\eqref{ILIs2ST}`. -/
noncomputable def sptTensorILI2 (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) : ℝ :=
  (sptWickTensorILI2 α ρ Λ Msq μ ν).re

theorem sptTensorILI2_def : sptTensorILI2 = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) ↦
    (sptWickTensorILI2 α ρ Λ Msq μ ν).re := by rfl

@[simp] theorem sptTensorILI2_apply (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) :
    sptTensorILI2 α ρ Λ Msq μ ν = (sptWickTensorILI2 α ρ Λ Msq μ ν).re := by rfl

/-- Complex Wick-rotated rank-4 Schwinger proper-time tensor ILI `\eqref{ILIs3ST}`. -/
noncomputable def sptWickTensorILI4 (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ' σ : Fin 4) : ℂ :=
  (((α + 3).toNat.factorial : ℝ)⁻¹ : ℂ) *
    ∫ τ in Ioi (0 : ℝ), ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (4 + α) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
      ∫ k : EuclideanSpace ℝ (Fin 4),
        wickMomentum μ k * wickMomentum ν k * wickMomentum ρ' k * wickMomentum σ k *
          ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)

theorem sptWickTensorILI4_def :
    sptWickTensorILI4 = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ' σ : Fin 4) ↦
      (((α + 3).toNat.factorial : ℝ)⁻¹ : ℂ) *
        ∫ τ in Ioi (0 : ℝ),
          ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (4 + α) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
            ∫ k : EuclideanSpace ℝ (Fin 4),
              wickMomentum μ k * wickMomentum ν k * wickMomentum ρ' k * wickMomentum σ k *
                ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ) := by rfl

/-- Rank-4 Schwinger proper-time tensor ILI `\eqref{ILIs3ST}`. -/
noncomputable def sptTensorILI4 (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ' σ : Fin 4) : ℝ :=
  (sptWickTensorILI4 α ρ Λ Msq μ ν ρ' σ).re

theorem sptTensorILI4_def :
    sptTensorILI4 = fun (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ' σ : Fin 4) ↦
      (sptWickTensorILI4 α ρ Λ Msq μ ν ρ' σ).re := by rfl

@[simp] theorem sptTensorILI4_apply (α : ℤ) (ρ : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ' σ : Fin 4) :
    sptTensorILI4 α ρ Λ Msq μ ν ρ' σ = (sptWickTensorILI4 α ρ Λ Msq μ ν ρ' σ).re := by rfl

/-- Normalization denominator
$\int_0^\infty \frac{du}{u}\rho(u)(u M_\Lambda^2)^n e^{-u M_\Lambda^2}$ in
`\eqref{176}`–`\eqref{178}`. -/
noncomputable def sptDenom (n : ℕ) (ρ : ℝ → ℝ) (ML : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2))

theorem sptDenom_def : sptDenom = fun (n : ℕ) (ρ : ℝ → ℝ) (ML : ℝ) ↦
    ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2)) := by rfl

@[simp] theorem sptDenom_apply (n : ℕ) (ρ : ℝ → ℝ) (ML : ℝ) : sptDenom n ρ ML =
    ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2)) := by rfl

/-- Generalized Schwinger proper-time regulator of order `n` (`\eqref{176}`–`\eqref{178}`). -/
noncomputable def sptGenRegulator (n : ℕ) (ρ : ℝ → ℝ) (ML x : ℝ) : ℝ :=
  (∫ u in Ioi (0 : ℝ),
      u⁻¹ * ρ u * (u * (x ^ 2 + ML ^ 2)) ^ n * Real.exp (-(u * (x ^ 2 + ML ^ 2)))) /
    sptDenom n ρ ML

theorem sptGenRegulator_def : sptGenRegulator = fun (n : ℕ) (ρ : ℝ → ℝ) (ML x : ℝ) ↦
    (∫ u in Ioi (0 : ℝ),
        u⁻¹ * ρ u * (u * (x ^ 2 + ML ^ 2)) ^ n * Real.exp (-(u * (x ^ 2 + ML ^ 2)))) /
      sptDenom n ρ ML := by rfl

@[simp] theorem sptGenRegulator_apply (n : ℕ) (ρ : ℝ → ℝ) (ML x : ℝ) :
    sptGenRegulator n ρ ML x = (∫ u in Ioi (0 : ℝ),
        u⁻¹ * ρ u * (u * (x ^ 2 + ML ^ 2)) ^ n * Real.exp (-(u * (x ^ 2 + ML ^ 2)))) /
      sptDenom n ρ ML := by rfl

/-- Normalization `sptGenRegulator n ρ ML 0 = 1` whenever `sptDenom n ρ ML ≠ 0`. -/
theorem sptGenRegulator_zero (n : ℕ) (ρ : ℝ → ℝ) {ML : ℝ} (hden : sptDenom n ρ ML ≠ 0) :
    sptGenRegulator n ρ ML 0 = 1 := by
  rw [sptGenRegulator_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [← sptDenom_apply, div_self hden]

/-- Generalized proper-time scalar regulator $\eta_{-2\alpha}(x, M_\Lambda)$ `\eqref{176}`. -/
noncomputable def sptEta (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) : ℝ :=
  sptGenRegulator (α + 2).toNat ρ ML x

theorem sptEta_def : sptEta =
    fun (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) ↦ sptGenRegulator (α + 2).toNat ρ ML x := by rfl

@[simp] theorem sptEta_apply (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) :
    sptEta α ρ ML x = sptGenRegulator (α + 2).toNat ρ ML x := by rfl

/-- Generalized proper-time rank-2 regulator $\theta_{-2\alpha}(x, M_\Lambda)$ `\eqref{177}`. -/
noncomputable def sptTheta (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) : ℝ :=
  sptGenRegulator (α + 3).toNat ρ ML x

theorem sptTheta_def : sptTheta =
    fun (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) ↦ sptGenRegulator (α + 3).toNat ρ ML x := by rfl

@[simp] theorem sptTheta_apply (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) :
    sptTheta α ρ ML x = sptGenRegulator (α + 3).toNat ρ ML x := by rfl

/-- Generalized proper-time rank-4 regulator $\kappa_{-2\alpha}(x, M_\Lambda)$ `\eqref{178}`. -/
noncomputable def sptKappa (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) : ℝ :=
  sptGenRegulator (α + 4).toNat ρ ML x

theorem sptKappa_def : sptKappa =
    fun (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) ↦ sptGenRegulator (α + 4).toNat ρ ML x := by rfl

@[simp] theorem sptKappa_apply (α : ℤ) (ρ : ℝ → ℝ) (ML x : ℝ) :
    sptKappa α ρ ML x = sptGenRegulator (α + 4).toNat ρ ML x := by rfl

private lemma integrableOn_cutoff_pow_exp {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u ↦ u⁻¹ * ρ u * (u * a) ^ n * Real.exp (-(u * a))) (Ioi (0 : ℝ)) := by
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  rcases hρ.decay_zero 1 with ⟨C, hC⟩
  have hcont : ContinuousOn (fun u ↦ u⁻¹ * ρ u * (u * a) ^ n * Real.exp (-(u * a))) (Ioi 0) :=
    (((continuousOn_id.inv₀ fun _ hu ↦ ne_of_gt hu).mul hρ.continuousOn).mul
      ((continuousOn_id.mul continuousOn_const).pow n)).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn
  have hIoc :
      IntegrableOn (fun u ↦ u⁻¹ * ρ u * (u * a) ^ n * Real.exp (-(u * a))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ max C 0 * a ^ n) (Ioc (0 : ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hu.1, abs_pow, abs_mul,
      abs_of_pos hu.1, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    calc u⁻¹ * |ρ u| * (u * a) ^ n * Real.exp (-(u * a))
        ≤ u⁻¹ * (max C 0 * u) * a ^ n * 1 := by
          have h1 : |ρ u| ≤ max C 0 * u := by
            have hbd := hC u hu; rw [pow_one] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hu.1.le)
          have h2 : (u * a) ^ n ≤ a ^ n := by
            simpa [one_mul] using pow_le_pow_left₀ (mul_nonneg hu.1.le ha.le)
              (mul_le_mul_of_nonneg_right hu.2 ha.le) n
          have h3 : Real.exp (-(u * a)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.1.le ha.le))
          have hnn0 : 0 ≤ u⁻¹ * (max C 0 * u) :=
            mul_nonneg (inv_nonneg.mpr hu.1.le) (mul_nonneg (le_max_right C 0) hu.1.le)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hu.1.le))
            h2 (pow_nonneg (mul_nonneg hu.1.le ha.le) n) hnn0)
            h3 (Real.exp_pos _).le (mul_nonneg hnn0 (pow_nonneg ha.le n))
      _ = max C 0 * a ^ n := by field_simp [hu.1.ne']
  have hIoi :
      IntegrableOn (fun u ↦ u⁻¹ * ρ u * (u * a) ^ n * Real.exp (-(u * a))) (Ioi 1) := by
    refine (((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul (M * a ^ n)).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hu0, abs_pow, abs_mul,
      abs_of_pos hu0, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    calc u⁻¹ * |ρ u| * (u * a) ^ n * Real.exp (-(u * a))
        ≤ 1 * M * (u * a) ^ n * Real.exp (-(u * a)) := by
          gcongr
          · exact inv_le_one_of_one_le₀ hu.le
          · exact hM u hu0
      _ = M * a ^ n * (u ^ n * Real.exp (-(a * u))) := by rw [mul_pow, mul_comm u a]; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

/-- Positivity of `sptDenom n ρ ML` for nonnegative Schwinger cutoffs when `ML ≠ 0`. -/
theorem sptDenom_pos_of_nonneg (n : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    (hnn : ∀ u > 0, 0 ≤ ρ u) {ML : ℝ} (hML : ML ≠ 0) :
    0 < sptDenom n ρ ML := by
  have ha : 0 < ML ^ 2 := sq_pos_of_ne_zero hML
  rcases hρ.decay_one_atTop 1 with ⟨C, hC⟩
  let u₀ : ℝ := max 1 (2 * |C| + 1)
  have hu₀_pos : 0 < u₀ := by positivity
  have hρ_lower : ∀ u ≥ u₀, 1 / 2 ≤ ρ u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hu₀_pos hu
    have h2 : |1 - ρ u| ≤ |C| / u := by
      rw [le_div_iff₀ hu0, mul_comm]
      simpa [pow_one] using (hC u ((le_max_left _ _).trans hu)).trans (le_abs_self C)
    have h3 : |C| / u ≤ 1 / 2 := (div_le_iff₀ hu0).mpr (by
      have := (le_max_right (1 : ℝ) (2 * |C| + 1)).trans hu; linarith)
    linarith [(abs_le.mp (h2.trans h3)).2]
  let g : ℝ → ℝ := fun u ↦ u⁻¹ * (1 / 2) * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2))
  have hg_cont : ContinuousOn g (Icc u₀ (u₀ + 1)) :=
    (((continuousOn_id.inv₀ (s := Icc u₀ (u₀ + 1)) fun _ hu ↦
        ne_of_gt (lt_of_lt_of_le hu₀_pos hu.1)).mul
      continuousOn_const).mul ((continuousOn_id.mul continuousOn_const).pow n)).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn
  have hg_pos : ∀ u ∈ Icc u₀ (u₀ + 1), 0 < g u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hu₀_pos hu.1; positivity
  have hsub : Icc u₀ (u₀ + 1) ⊆ Ioi (0 : ℝ) := fun _ hu ↦ lt_of_lt_of_le hu₀_pos hu.1
  have hpos_int : 0 < ∫ u in Icc u₀ (u₀ + 1), g u :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun u hu ↦ (hg_pos u hu).le) hg_cont.integrableOn_Icc).mpr (by
        rw [inter_eq_right.mpr fun u hu ↦ (hg_pos u hu).ne', Real.volume_Icc]; simp)
  have hf_int := integrableOn_cutoff_pow_exp hρ n ha
  have hmono1 : ∫ u in Icc u₀ (u₀ + 1), g u ≤
      ∫ u in Icc u₀ (u₀ + 1), u⁻¹ * ρ u * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2)) :=
    setIntegral_mono_on hg_cont.integrableOn_Icc (hf_int.mono_set hsub) measurableSet_Icc
      fun u hu ↦ by
        have hu0 : 0 ≤ u := (lt_of_lt_of_le hu₀_pos hu.1).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hρ_lower u hu.1) (inv_nonneg.mpr hu0)) (pow_nonneg (mul_nonneg hu0 ha.le) n))
          (Real.exp_pos _).le
  exact hpos_int.trans_le (hmono1.trans (setIntegral_mono_set hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hu.le) (hnn u hu))
        (pow_nonneg (mul_nonneg hu.le ha.le) n)) (Real.exp_pos _).le) hsub.eventuallySubset))

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
  have hIoc : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (1 : ℝ)) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hu).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 k), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (le_self_pow₀ hx.le (by decide)) hu.le)))
      (pow_nonneg hx0 k)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integral_euclid_norm_pow_mul_exp {τ : ℝ} (hτ : 0 < τ) (j : ℕ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ (2 * j) * Real.exp (-(τ * ‖k‖ ^ 2))) ∧
      (∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ (2 * j) * Real.exp (-(τ * ‖k‖ ^ 2))) =
        π ^ 2 * (((j + 1).factorial : ℝ)) * (τ ^ (2 + j))⁻¹ := by
  let h : ℝ → ℝ := fun r ↦ r ^ (2 * j) * Real.exp (-(τ * r ^ 2))
  have hcont : Continuous h :=
    (continuous_pow (2 * j)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ 3 * h r) (Ioi (0 : ℝ)) := by
    simpa [h, pow_add, mul_assoc] using integrable_pow_mul_exp_neg_sq (3 + 2 * j) hτ
  have hint : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ h ‖k‖) := by
    refine ⟨(hcont.comp continuous_norm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_comp_norm hcont.measurable.eNorm,
      finrank_euclideanSpace_fin]
    have hIoi_lint : ∫⁻ r in Ioi (0 : ℝ), ‖h r‖ₑ * ENNReal.ofReal (r ^ 3) < ⊤ := by
      have heq : ∫⁻ r in Ioi (0 : ℝ), ‖h r‖ₑ * ENNReal.ofReal (r ^ 3) =
          ∫⁻ r in Ioi (0 : ℝ), ‖r ^ 3 * h r‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
          simp only [← ofReal_norm, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (pow_nonneg hr.le 3), ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
          rw [mul_comm]
      rw [heq]; exact hIoi.hasFiniteIntegral
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
    simpa using hIoi_lint
  refine ⟨hint, ?_⟩
  have hcomp := MeasureTheory.integral_comp_norm (V := EuclideanSpace ℝ (Fin 4))
    hcont.measurable hint
  rw [finrank_euclideanSpace_fin, volume_ball_fin4] at hcomp
  have hr_eq : (fun r : ℝ ↦ r ^ (4 - 1) * h r) =
      fun r : ℝ ↦ r ^ ((3 + 2 * j : ℕ) : ℝ) * Real.exp (-τ * r ^ (2 : ℝ)) := by
    funext r; dsimp only [h]; rw [Real.rpow_natCast, Real.rpow_two, neg_mul]; norm_num; ring
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) j] : (-1 : ℝ) < (3 + 2 * j : ℕ)) hτ
  have hexp : (((3 + 2 * j : ℕ) : ℝ) + 1) / 2 = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hr_eq, hgam, hexp, Real.Gamma_nat_eq_factorial,
    show -(((3 + 2 * j : ℕ) : ℝ) + 1) / 2 = -((2 + j : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hτ.le, Real.rpow_natCast] at hcomp
  rw [hcomp]; ring

private lemma integrable_spt_prod {n j : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        |p.1|⁻¹ * |ρ (Λ ^ 2 * p.1)| * |p.1| ^ n * ‖p.2‖ ^ (2 * j) *
          Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun τ k ↦
    |τ|⁻¹ * |ρ (Λ ^ 2 * τ)| * |τ| ^ n * ‖k‖ ^ (2 * j) * Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))
  have h_aem : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun τ : ℝ ↦ |ρ (Λ ^ 2 * τ)|) μ :=
      (hρ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun τ hτ ↦ mul_pos (sq_pos_of_pos hΛ) hτ).abs.aestronglyMeasurable measurableSet_Ioi
    have h_abs_fst : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ |p.1|) :=
      continuous_abs.measurable.comp measurable_fst
    have h_rest : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        |p.1|⁻¹ * |p.1| ^ n * ‖p.2‖ ^ (2 * j) * Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq)))) :=
      (((h_abs_fst.inv.mul (h_abs_fst.pow_const n)).mul
        ((continuous_norm.measurable.comp measurable_snd).pow_const (2 * j))).mul
        (Real.continuous_exp.measurable.comp ((measurable_fst.mul
          (((continuous_norm.measurable.comp measurable_snd).pow_const 2).add
            measurable_const)).neg)))
    refine (hm.comp_fst.mul h_rest.aestronglyMeasurable).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.mul_apply, Function.uncurry, F]; ring
  refine (integrable_prod_iff h_aem).mpr ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
    have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦ Function.uncurry F (τ, k)) = fun k ↦
        (|τ|⁻¹ * |ρ (Λ ^ 2 * τ)| * |τ| ^ n * Real.exp (-(τ * Msq))) *
          (‖k‖ ^ (2 * j) * Real.exp (-(τ * ‖k‖ ^ 2))) := by
      funext k; simp only [Function.uncurry, F, mul_add, neg_add, Real.exp_add]; ring
    rw [heq]; exact (integral_euclid_norm_pow_mul_exp hτ j).1.const_mul _
  · rcases hρ.decay_zero_all (2 + j) with ⟨C, _, hC⟩
    let K : ℝ := C * Λ ^ (2 * (2 + j)) * (π ^ 2 * ((j + 1).factorial : ℝ))
    have hdom : Integrable (fun τ : ℝ ↦ K * (τ ^ (n - 1) * Real.exp (-(Msq * τ)))) μ :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) hM).const_mul K
    refine hdom.mono' (h_aem.norm.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ0 : 0 < τ)
    have hcongr : (∫ k : EuclideanSpace ℝ (Fin 4), ‖Function.uncurry F (τ, k)‖) =
        (τ⁻¹ * |ρ (Λ ^ 2 * τ)| * τ ^ n * Real.exp (-(τ * Msq))) *
          ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ (2 * j) * Real.exp (-(τ * ‖k‖ ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      have hnn : 0 ≤ F τ k := by positivity
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [F]; rw [abs_of_pos hτ0, mul_add, neg_add, Real.exp_add]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hcongr,
      (integral_euclid_norm_pow_mul_exp hτ0 j).2]
    have hbd := hC (Λ ^ 2 * τ) (mul_pos (sq_pos_of_pos hΛ) hτ0); rw [mul_pow, ← pow_mul] at hbd
    have hτ_pow : τ⁻¹ * τ ^ n = τ ^ (n - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; field_simp [hτ0.ne']
    calc τ⁻¹ * |ρ (Λ ^ 2 * τ)| * τ ^ n * Real.exp (-(τ * Msq)) *
            (π ^ 2 * ((j + 1).factorial : ℝ) * (τ ^ (2 + j))⁻¹)
        ≤ τ⁻¹ * (C * (Λ ^ (2 * (2 + j)) * τ ^ (2 + j))) * τ ^ n * Real.exp (-(τ * Msq)) *
            (π ^ 2 * ((j + 1).factorial : ℝ) * (τ ^ (2 + j))⁻¹) := by gcongr
      _ = K * (τ ^ (n - 1) * Real.exp (-(Msq * τ))) := by
          dsimp only [K]; rw [mul_comm τ Msq, ← hτ_pow]; field_simp [hτ0.ne']

private lemma integral_spt_tau (n : ℕ) (ρ : ℝ → ℝ)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) {ML : ℝ} (hML : ML ^ 2 = Msq / Λ ^ 2)
    (hden : sptDenom n ρ ML ≠ 0) (k : EuclideanSpace ℝ (Fin 4)) :
    (∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))) =
      sptDenom n ρ ML * ((‖k‖ ^ 2 + Msq) ^ (-(n : ℤ)) * sptGenRegulator n ρ ML (‖k‖ / Λ)) := by
  let a : ℝ := ‖k‖ ^ 2 + Msq
  have ha : 0 < a := by positivity
  have hc : 0 < Λ ^ 2 := sq_pos_of_pos hΛ
  let g : ℝ → ℝ := fun u ↦ u⁻¹ * ρ u * (u * (a / Λ ^ 2)) ^ n * Real.exp (-(u * (a / Λ ^ 2)))
  have hcomp := integral_comp_mul_left_Ioi g 0 hc; rw [mul_zero, smul_eq_mul] at hcomp
  have hτ_eq : (∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * a))) =
      ∫ τ in Ioi (0 : ℝ), a ^ (-(n : ℤ)) * (Λ ^ 2 * g (Λ ^ 2 * τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ0 : 0 < τ) ↦ ?_
    dsimp only [g]
    rw [show Λ ^ 2 * τ * (a / Λ ^ 2) = τ * a by field_simp [hΛ.ne'], mul_pow,
      zpow_neg, zpow_natCast]
    field_simp [hc.ne', hτ0.ne', ha.ne']
  rw [hτ_eq, integral_const_mul, integral_const_mul, hcomp,
    show a ^ (-(n : ℤ)) * (Λ ^ 2 * ((Λ ^ 2)⁻¹ * ∫ y in Ioi (0 : ℝ), g y)) =
      a ^ (-(n : ℤ)) * ((Λ ^ 2 * (Λ ^ 2)⁻¹) * ∫ y in Ioi (0 : ℝ), g y) by ring,
    mul_inv_cancel₀ hc.ne', one_mul, sptGenRegulator_apply,
    mul_left_comm (sptDenom n ρ ML), mul_div_assoc', mul_div_cancel_left₀ _ hden]
  dsimp only [a]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  dsimp only [g]
  rw [show (‖k‖ / Λ) ^ 2 + ML ^ 2 = (‖k‖ ^ 2 + Msq) / Λ ^ 2 by rw [hML, div_pow]; ring]

/-- Equivalence between Schwinger proper-time scalar ILI `\eqref{ILIs1ST}` and the momentum-space
scalar ILI with generalized regulator `sptEta`. -/
theorem sptScalarILI_eq_scalarILI_sptEta {α : ℤ} (hα : -1 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq)
    (hden : sptDenom (α + 2).toNat ρ (√Msq / Λ) ≠ 0) :
    sptScalarILI α ρ Λ Msq =
      (sptDenom (α + 2).toNat ρ (√Msq / Λ) / (((α + 1).toNat).factorial : ℝ)) *
        scalarILI α (sptEta α ρ (√Msq / Λ)) Λ Msq := by
  let n : ℕ := (α + 2).toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_int : (n : ℤ) = 2 + α := by dsimp [n]; omega
  let ML : ℝ := √Msq / Λ
  have hML : ML ^ 2 = Msq / Λ ^ 2 := by dsimp [ML]; rw [div_pow, Real.sq_sqrt hM.le]
  let F : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun τ k ↦
    τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h_aem : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    have hm_ρ : AEStronglyMeasurable (fun τ : ℝ ↦ ρ (Λ ^ 2 * τ)) μ :=
      (hρ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun τ hτ ↦ mul_pos (sq_pos_of_pos hΛ) hτ).aestronglyMeasurable measurableSet_Ioi
    have h_rest : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        p.1⁻¹ * p.1 ^ n * Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq)))) :=
      (measurable_fst.inv.mul (measurable_fst.pow_const n)).mul
        (Real.continuous_exp.measurable.comp ((measurable_fst.mul
          (((continuous_norm.measurable.comp measurable_snd).pow_const 2).add
            measurable_const)).neg))
    refine (hm_ρ.comp_fst.mul h_rest.aestronglyMeasurable).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.mul_apply, Function.uncurry, F]; ring
  have hprod : Integrable (Function.uncurry F) (μ.prod volume) :=
    (integrable_spt_prod (j := 0) hn1 hρ hΛ hM).mono' h_aem (ae_of_all _ fun p ↦ by
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_pow, abs_of_pos (Real.exp_pos _)]; exact le_of_eq (by ring))
  rw [sptScalarILI_apply]
  have hτ_eq : (∫ τ in Ioi (0 : ℝ), τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (2 + α) * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))) =
      (2 * π) ^ (-4 : ℤ) * ∫ τ in Ioi (0 : ℝ), ∫ k : EuclideanSpace ℝ (Fin 4), F τ k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [← hn_int, zpow_natCast,
      show τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * (2 * π) ^ (-4 : ℤ) *
          ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) =
        (2 * π) ^ (-4 : ℤ) * ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n) *
          ∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-(τ * (‖k‖ ^ 2 + Msq)))) by ring]
    congr 1; rw [← integral_const_mul]
  rw [hτ_eq, integral_integral_swap hprod]
  have hk_eq : (∫ k : EuclideanSpace ℝ (Fin 4), ∫ τ in Ioi (0 : ℝ), F τ k) =
      sptDenom n ρ ML * ∫ k : EuclideanSpace ℝ (Fin 4),
        (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * sptEta α ρ ML (‖k‖ / Λ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only [F]; rw [integral_spt_tau n ρ hΛ hM hML hden k, ← hn_int, sptEta_apply]
  rw [hk_eq, scalarILI_apply]; ring

private lemma measurable_wickMomentum (μ : Fin 4) :
    Measurable (fun k : EuclideanSpace ℝ (Fin 4) ↦ wickMomentum μ k) := by
  simp only [wickMomentum_def]
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).measurable)

private lemma norm_wickMomentum_le (μ : Fin 4) (k : EuclideanSpace ℝ (Fin 4)) :
    ‖wickMomentum μ k‖ ≤ ‖k‖ := by
  have hwf : ‖wickFactor μ‖ = 1 := by simp [wickFactor_apply]; split_ifs <;> simp
  rw [wickMomentum_apply, norm_mul, hwf, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact PiLp.norm_apply_le k μ

private lemma sptWick_integral_eq {n j : ℕ} (hn1 : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq)
    {ML : ℝ} (hML : ML ^ 2 = Msq / Λ ^ 2) (hden : sptDenom n ρ ML ≠ 0)
    {w : EuclideanSpace ℝ (Fin 4) → ℂ} (hw_meas : Measurable w)
    (hw_bd : ∀ k, ‖w k‖ ≤ ‖k‖ ^ (2 * j)) :
    (∫ τ in Ioi (0 : ℝ),
        ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (n : ℤ) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
          ∫ k : EuclideanSpace ℝ (Fin 4),
            w k * ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)) =
      ((2 * π) ^ (-4 : ℤ) : ℂ) * (sptDenom n ρ ML : ℂ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          w k * (((‖k‖ ^ 2 + Msq) ^ (-(n : ℤ)) * sptGenRegulator n ρ ML (‖k‖ / Λ) : ℝ) : ℂ) := by
  let F : ℝ → EuclideanSpace ℝ (Fin 4) → ℂ := fun τ k ↦
    w k * ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)
  let μm : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h_aem : AEStronglyMeasurable (Function.uncurry F) (μm.prod volume) := by
    have hm_ρ : AEStronglyMeasurable (fun τ : ℝ ↦ (ρ (Λ ^ 2 * τ) : ℂ)) μm :=
      (Complex.continuous_ofReal.comp_continuousOn (hρ.continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn
        fun τ hτ ↦ mul_pos (sq_pos_of_pos hΛ) hτ)).aestronglyMeasurable measurableSet_Ioi
    have h_rest : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        w p.2 * ((p.1⁻¹ * p.1 ^ n * Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq))) : ℝ) : ℂ)) :=
      (hw_meas.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_fst.inv.mul (measurable_fst.pow_const n)).mul
          (Real.continuous_exp.measurable.comp ((measurable_fst.mul
            (((continuous_norm.measurable.comp measurable_snd).pow_const 2).add
              measurable_const)).neg))))
    refine (hm_ρ.comp_fst.mul h_rest.aestronglyMeasurable).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.mul_apply, Function.uncurry, F, Complex.ofReal_mul]; ring
  have hprod : Integrable (Function.uncurry F) (μm.prod volume) :=
    (integrable_spt_prod (j := j) hn1 hρ hΛ hM).mono' h_aem (ae_of_all _ fun p ↦ by
      simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_pow, abs_of_pos (Real.exp_pos _)]
      calc ‖w p.2‖ * (|p.1|⁻¹ * |ρ (Λ ^ 2 * p.1)| * |p.1| ^ n *
              Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq))))
          ≤ ‖p.2‖ ^ (2 * j) * (|p.1|⁻¹ * |ρ (Λ ^ 2 * p.1)| * |p.1| ^ n *
              Real.exp (-(p.1 * (‖p.2‖ ^ 2 + Msq)))) := by gcongr; exact hw_bd p.2
        _ = _ := by ring)
  have hτ_eq : (∫ τ in Ioi (0 : ℝ),
        ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (n : ℤ) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) *
          ∫ k : EuclideanSpace ℝ (Fin 4),
            w k * ((Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)) =
      ((2 * π) ^ (-4 : ℤ) : ℂ) * ∫ τ in Ioi (0 : ℝ), ∫ k : EuclideanSpace ℝ (Fin 4), F τ k := by
    rw [← integral_const_mul (((2 * π) ^ (-4 : ℤ) : ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hlhs : ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ (n : ℤ) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) =
        ((2 * π) ^ (-4 : ℤ) : ℂ) * ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n : ℝ) : ℂ) := by
      simp only [zpow_natCast, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_ofNat]
      ring
    rw [hlhs, mul_assoc]; congr 1
    rw [← integral_const_mul ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n : ℝ) : ℂ)]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only [F]; simp only [Complex.ofReal_mul]; ring
  rw [hτ_eq, integral_integral_swap hprod]
  have hk_eq : (∫ k : EuclideanSpace ℝ (Fin 4), ∫ τ in Ioi (0 : ℝ), F τ k) =
      (sptDenom n ρ ML : ℂ) * ∫ k : EuclideanSpace ℝ (Fin 4),
        w k * (((‖k‖ ^ 2 + Msq) ^ (-(n : ℤ)) * sptGenRegulator n ρ ML (‖k‖ / Λ) : ℝ) : ℂ) := by
    rw [← integral_const_mul (sptDenom n ρ ML : ℂ)]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    have hof : (∫ τ in Ioi (0 : ℝ),
          ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ)) =
        ((∫ τ in Ioi (0 : ℝ),
          τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ) :=
      integral_ofReal
    have hpull : (∫ τ in Ioi (0 : ℝ), F τ k) =
        w k * ∫ τ in Ioi (0 : ℝ),
          ((τ⁻¹ * ρ (Λ ^ 2 * τ) * τ ^ n * Real.exp (-(τ * (‖k‖ ^ 2 + Msq))) : ℝ) : ℂ) := by
      simp only [F, integral_const_mul]
    dsimp only; rw [hpull, hof, integral_spt_tau n ρ hΛ hM hML hden k]; push_cast; ring
  rw [hk_eq]; ring

/-- Equivalence between Schwinger proper-time rank-2 tensor ILI `\eqref{ILIs2ST}` and the
momentum-space rank-2 tensor ILI with generalized regulator `sptTheta`. -/
theorem sptTensorILI2_eq_tensorILI2_sptTheta {α : ℤ} (hα : -2 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq)
    (hden : sptDenom (α + 3).toNat ρ (√Msq / Λ) ≠ 0) (μ ν : Fin 4) :
    sptTensorILI2 α ρ Λ Msq μ ν =
      (sptDenom (α + 3).toNat ρ (√Msq / Λ) / (((α + 2).toNat).factorial : ℝ)) *
        tensorILI2 α (sptTheta α ρ (√Msq / Λ)) Λ Msq μ ν := by
  let n : ℕ := (α + 3).toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_int : (n : ℤ) = 3 + α := by dsimp [n]; omega
  let ML : ℝ := √Msq / Λ
  have hML : ML ^ 2 = Msq / Λ ^ 2 := by dsimp [ML]; rw [div_pow, Real.sq_sqrt hM.le]
  have hwick : sptWickTensorILI2 α ρ Λ Msq μ ν =
      ((sptDenom n ρ ML / (((α + 2).toNat).factorial : ℝ) : ℝ) : ℂ) *
        wickTensorILI2 α (sptTheta α ρ ML) Λ Msq μ ν := by
    rw [sptWickTensorILI2_def, wickTensorILI2_def]; dsimp only; rw [← hn_int]
    have hmain := sptWick_integral_eq (j := 1) hn1 hρ hΛ hM hML hden
      (w := fun k ↦ wickMomentum μ k * wickMomentum ν k)
      ((measurable_wickMomentum μ).mul (measurable_wickMomentum ν)) (fun k ↦ by
        rw [norm_mul, show 2 * 1 = 2 by norm_num, sq]
        exact mul_le_mul (norm_wickMomentum_le μ k) (norm_wickMomentum_le ν k)
          (norm_nonneg _) (norm_nonneg _))
    rw [hmain]; simp only [sptTheta_apply]; push_cast; ring
  rw [sptTensorILI2_apply, tensorILI2_apply, hwick, Complex.re_ofReal_mul]

/-- Equivalence between Schwinger proper-time rank-4 tensor ILI `\eqref{ILIs3ST}` and the
momentum-space rank-4 tensor ILI with generalized regulator `sptKappa`. -/
theorem sptTensorILI4_eq_tensorILI4_sptKappa {α : ℤ} (hα : -3 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq)
    (hden : sptDenom (α + 4).toNat ρ (√Msq / Λ) ≠ 0) (μ ν ρ' σ : Fin 4) :
    sptTensorILI4 α ρ Λ Msq μ ν ρ' σ =
      (sptDenom (α + 4).toNat ρ (√Msq / Λ) / (((α + 3).toNat).factorial : ℝ)) *
        tensorILI4 α (sptKappa α ρ (√Msq / Λ)) Λ Msq μ ν ρ' σ := by
  let n : ℕ := (α + 4).toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_int : (n : ℤ) = 4 + α := by dsimp [n]; omega
  let ML : ℝ := √Msq / Λ
  have hML : ML ^ 2 = Msq / Λ ^ 2 := by dsimp [ML]; rw [div_pow, Real.sq_sqrt hM.le]
  have hwick : sptWickTensorILI4 α ρ Λ Msq μ ν ρ' σ =
      ((sptDenom n ρ ML / (((α + 3).toNat).factorial : ℝ) : ℝ) : ℂ) *
        wickTensorILI4 α (sptKappa α ρ ML) Λ Msq μ ν ρ' σ := by
    rw [sptWickTensorILI4_def, wickTensorILI4_def]; dsimp only; rw [← hn_int]
    have hmain := sptWick_integral_eq (j := 2) hn1 hρ hΛ hM hML hden
      (w := fun k ↦ wickMomentum μ k * wickMomentum ν k * wickMomentum ρ' k * wickMomentum σ k)
      ((((measurable_wickMomentum μ).mul (measurable_wickMomentum ν)).mul
        (measurable_wickMomentum ρ')).mul (measurable_wickMomentum σ)) (fun k ↦
        calc ‖wickMomentum μ k * wickMomentum ν k * wickMomentum ρ' k * wickMomentum σ k‖
            = (‖wickMomentum μ k‖ * ‖wickMomentum ν k‖) *
                (‖wickMomentum ρ' k‖ * ‖wickMomentum σ k‖) := by simp only [norm_mul]; ring
          _ ≤ (‖k‖ * ‖k‖) * (‖k‖ * ‖k‖) :=
              mul_le_mul (mul_le_mul (norm_wickMomentum_le μ k) (norm_wickMomentum_le ν k)
                  (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul (norm_wickMomentum_le ρ' k) (norm_wickMomentum_le σ k)
                  (norm_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
          _ = ‖k‖ ^ (2 * 2) := by ring)
    rw [hmain]; simp only [sptKappa_apply]; push_cast; ring
  rw [sptTensorILI4_apply, tensorILI4_apply, hwick, Complex.re_ofReal_mul]

end ProperTimeILIs

/-! ### 2. Small-Mass Asymptotic Limit and Order-1 Enhancement -/

section SmallMassLimit

/-- Any `IsSchwingerCutoff` function satisfies `ρ u → 0` as `u → 0⁺`. -/
theorem IsSchwingerCutoff.tendsto_zero {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
  rcases hρ.decay_zero 1 with ⟨C, hC⟩
  have hlim : Tendsto (fun u : ℝ ↦ max C 0 * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Continuous.tendsto (by fun_prop : Continuous (fun u : ℝ ↦ max C 0 * u))
      0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  rw [Real.norm_eq_abs]; have hbd := hC u hu; rw [pow_one] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hu.1.le)

/-- Any `IsSchwingerCutoff` function satisfies `ρ u → 1` as `u → ∞`. -/
theorem IsSchwingerCutoff.tendsto_atTop {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    Tendsto ρ atTop (𝓝 1) := by
  rcases hρ.decay_one_atTop 1 with ⟨C, hC⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := max C 0)).div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simp only [Real.norm_eq_abs, id_eq]
  rw [abs_sub_comm, le_div_iff₀ (by linarith : 0 < u), mul_comm]
  have hbd := hC u hu; rw [pow_one] at hbd
  exact hbd.trans (le_max_left C 0)

/-- Substitution $y = u M_\Lambda^2$ `\eqref{182}` in `sptDenom`. -/
theorem sptDenom_eq_subst (n : ℕ) (ρ : ℝ → ℝ) {ML : ℝ} (hML : ML ≠ 0) :
    sptDenom n ρ ML =
      ∫ y in Ioi (0 : ℝ), y⁻¹ * ρ (y / ML ^ 2) * y ^ n * Real.exp (-y) := by
  have hc : 0 < ML ^ 2 := sq_pos_of_ne_zero hML
  let f : ℝ → ℝ := fun y ↦ y⁻¹ * ρ (y / ML ^ 2) * y ^ n * Real.exp (-y)
  have hcomp := integral_comp_mul_left_Ioi f 0 hc; rw [mul_zero, smul_eq_mul] at hcomp
  have h_eq : (∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * ML ^ 2) ^ n * Real.exp (-(u * ML ^ 2))) =
      ∫ u in Ioi (0 : ℝ), ML ^ 2 * f (ML ^ 2 * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      dsimp only [f]; rw [mul_div_cancel_left₀ u hc.ne', mul_comm u (ML ^ 2)]
      field_simp [hc.ne', hu.ne']
  rw [sptDenom_apply, h_eq, integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne',
    one_mul]

/-- Small-mass denominator limit `\eqref{183}`:
$\lim_{M_\Lambda \to 0^+} \mathrm{sptDenom}\, n\, \rho\, M_\Lambda = (n - 1)!$. -/
theorem tendsto_sptDenom_nhds_factorial {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) :
    Tendsto (fun ML ↦ sptDenom n ρ ML) (𝓝[>] 0) (𝓝 (((n - 1).factorial : ℝ))) := by
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  let F : ℝ → ℝ → ℝ := fun ML y ↦ y ^ (n - 1) * ρ (y / ML ^ 2) * Real.exp (-y)
  have hmeas : ∀ᶠ ML in 𝓝[>] 0, AEStronglyMeasurable (F ML) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with ML (hML : 0 < ML)
    exact (((continuousOn_pow (n - 1)).mul (hρ.continuousOn.comp
      (continuous_id.div_const (ML ^ 2)).continuousOn fun y hy ↦
        div_pos hy (sq_pos_of_pos hML))).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ ML in 𝓝[>] 0, ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖F ML y‖ ≤ M * (y ^ (n - 1) * Real.exp (-y)) := by
    filter_upwards [self_mem_nhdsWithin] with ML (hML : 0 < ML)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy0 : 0 < y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hy0.le _),
      abs_of_pos (Real.exp_pos _)]
    calc y ^ (n - 1) * |ρ (y / ML ^ 2)| * Real.exp (-y)
        ≤ y ^ (n - 1) * M * Real.exp (-y) := by
          gcongr; exact hM (y / ML ^ 2) (div_pos hy0 (sq_pos_of_pos hML))
      _ = M * (y ^ (n - 1) * Real.exp (-y)) := by ring
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ML ↦ F ML y) (𝓝[>] 0) (𝓝 (y ^ (n - 1) * Real.exp (-y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hsq : Tendsto (fun ML : ℝ ↦ ML ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((continuous_pow 2 : Continuous (fun x : ℝ ↦ x ^ 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun x hx ↦ sq_pos_of_pos hx⟩
    have hdiv : Tendsto (fun ML : ℝ ↦ y / ML ^ 2) (𝓝[>] 0) atTop := by
      simpa only [Function.comp_def, ← div_eq_mul_inv] using
        (Tendsto.const_mul_atTop hy tendsto_inv_nhdsGT_zero).comp hsq
    simpa [F] using (tendsto_const_nhds.mul (hρ.tendsto_atTop.comp hdiv)).mul tendsto_const_nhds
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ M * (y ^ (n - 1) * Real.exp (-y))) hmeas hbound
    (by simpa only [one_mul] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos).const_mul M) hpt
  rw [show ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) = ((n - 1).factorial : ℝ) by
    simpa [one_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ML (hML : 0 < ML)
  rw [sptDenom_eq_subst n ρ hML.ne']
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hy_pow : y⁻¹ * y ^ n = y ^ (n - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; field_simp [hy.ne']
  dsimp only [F]; rw [← hy_pow]; ring

/-- Small-mass limit `\eqref{SPTregs}` for any generalized proper-time regulator:
$\lim_{M_\Lambda \to 0^+} \mathrm{sptGenRegulator}\, n\, \rho\, M_\Lambda\, x = \lambda_n(x)$. -/
theorem tendsto_sptGenRegulator_nhds_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    Tendsto (fun ML ↦ sptGenRegulator n ρ ML x) (𝓝[>] 0) (𝓝 (lambdaRegulator n ρ x)) := by
  have hden := tendsto_sptDenom_nhds_factorial hn hρ
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_cases hx : x = 0
  · subst hx; rw [lambdaRegulator_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hden (Ioi_mem_nhds hfac_pos)] with ML hML
    exact (sptGenRegulator_zero n ρ hML.ne').symm
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
    let F : ℝ → ℝ → ℝ := fun ML u ↦
      u⁻¹ * ρ u * (u * (x ^ 2 + ML ^ 2)) ^ n * Real.exp (-(u * (x ^ 2 + ML ^ 2)))
    have hmeas : ∀ᶠ ML in 𝓝[>] 0, AEStronglyMeasurable (F ML) (volume.restrict (Ioi (0 : ℝ))) :=
      Eventually.of_forall fun ML ↦
        (integrableOn_cutoff_pow_exp hρ n (by positivity)).aestronglyMeasurable
    have hbound : ∀ᶠ ML in 𝓝[>] 0, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖F ML u‖ ≤ (M * (x ^ 2 + 1) ^ n) * (u ^ (n - 1) * Real.exp (-(x ^ 2 * u))) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ML hML
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
      have hML2 : ML ^ 2 ≤ 1 := by
        rw [sq]; simpa using mul_le_mul hML.2 hML.2 hML.1.le zero_le_one
      have hpos : 0 < x ^ 2 + ML ^ 2 := by positivity
      have hu_eq : u⁻¹ * (u * (x ^ 2 + ML ^ 2)) ^ n = u ^ (n - 1) * (x ^ 2 + ML ^ 2) ^ n := by
        rw [mul_pow]; nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; field_simp [hu0.ne']
      have hpow_le : (x ^ 2 + ML ^ 2) ^ n ≤ (x ^ 2 + 1) ^ n :=
        pow_le_pow_left₀ hpos.le (by linarith) n
      have hexp_le : Real.exp (-(u * (x ^ 2 + ML ^ 2))) ≤ Real.exp (-(u * x ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg ML)) hu0.le))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hu0, abs_pow,
        abs_mul, abs_of_pos hu0, abs_of_pos hpos, abs_of_pos (Real.exp_pos _),
        show u⁻¹ * |ρ u| * (u * (x ^ 2 + ML ^ 2)) ^ n * Real.exp (-(u * (x ^ 2 + ML ^ 2))) =
          |ρ u| * (u⁻¹ * (u * (x ^ 2 + ML ^ 2)) ^ n) * Real.exp (-(u * (x ^ 2 + ML ^ 2))) by ring,
        hu_eq]
      calc |ρ u| * (u ^ (n - 1) * (x ^ 2 + ML ^ 2) ^ n) * Real.exp (-(u * (x ^ 2 + ML ^ 2)))
          ≤ M * (u ^ (n - 1) * (x ^ 2 + 1) ^ n) * Real.exp (-(u * x ^ 2)) :=
            mul_le_mul (mul_le_mul (hM u hu0) (mul_le_mul_of_nonneg_left hpow_le
              (pow_nonneg hu0.le _)) (by positivity) (by positivity))
              hexp_le (Real.exp_pos _).le (by positivity)
        _ = (M * (x ^ 2 + 1) ^ n) * (u ^ (n - 1) * Real.exp (-(x ^ 2 * u))) := by
            rw [mul_comm u (x ^ 2)]; ring
    have hpt : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun ML ↦ F ML u) (𝓝[>] 0)
          (𝓝 (u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2)))) := by
      filter_upwards with u
      have hcont : Continuous (fun ML : ℝ ↦ F ML u) :=
        (continuous_const.mul ((continuous_const.mul (continuous_const.add
          (continuous_pow 2))).pow n)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
            (continuous_pow 2))).neg)
      simpa [F] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hnum := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (M * (x ^ 2 + 1) ^ n) * (u ^ (n - 1) * Real.exp (-(x ^ 2 * u))))
      hmeas hbound ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) hx2).const_mul _) hpt
    refine (hnum.div hden hfac_pos.ne').congr' ?_ |>.trans_eq ?_
    · filter_upwards with ML; simp [sptGenRegulator_apply, F]
    · rw [lambdaRegulator_of_ne_zero n ρ hx, lambdaIntegral_apply, div_eq_inv_mul]

/-- Small-mass limit `\eqref{SPTregs}` for `sptEta`:
$\lim_{M_\Lambda \to 0^+} \eta_{-2\alpha}(x, M_\Lambda) = \lambda_{2 + \alpha}(x)$. -/
theorem tendsto_sptEta_nhds_lambdaRegulator {α : ℤ} (hα : -1 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    Tendsto (fun ML ↦ sptEta α ρ ML x) (𝓝[>] 0)
      (𝓝 (lambdaRegulator (α + 2).toNat ρ x)) :=
  tendsto_sptGenRegulator_nhds_lambdaRegulator (by omega) hρ x

/-- Small-mass limit `\eqref{SPTregs}` for `sptTheta`:
$\lim_{M_\Lambda \to 0^+} \theta_{-2\alpha}(x, M_\Lambda) = \lambda_{3 + \alpha}(x)$. -/
theorem tendsto_sptTheta_nhds_lambdaRegulator {α : ℤ} (hα : -2 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    Tendsto (fun ML ↦ sptTheta α ρ ML x) (𝓝[>] 0)
      (𝓝 (lambdaRegulator (α + 3).toNat ρ x)) :=
  tendsto_sptGenRegulator_nhds_lambdaRegulator (by omega) hρ x

/-- Small-mass limit `\eqref{SPTregs}` for `sptKappa`:
$\lim_{M_\Lambda \to 0^+} \kappa_{-2\alpha}(x, M_\Lambda) = \lambda_{4 + \alpha}(x)$. -/
theorem tendsto_sptKappa_nhds_lambdaRegulator {α : ℤ} (hα : -3 ≤ α) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    Tendsto (fun ML ↦ sptKappa α ρ ML x) (𝓝[>] 0)
      (𝓝 (lambdaRegulator (α + 4).toNat ρ x)) :=
  tendsto_sptGenRegulator_nhds_lambdaRegulator (by omega) hρ x

/-- At $\alpha = -1$, the auxiliary regulators $\tilde{\theta}_2 = 2\lambda_1 - \lambda_2$ and
$\tilde{\kappa}_2 = \frac{3}{2}\lambda_1 - \frac{1}{2}\lambda_3$ are enhanced of order `1`
`\eqref{C1eqn}`. -/
theorem spt_alpha_neg_one_enhanced_order_one {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    IsEnhancedOrder 1 (tildeTheta (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 2 ρ)) ∧
      IsEnhancedOrder 1 (tildeKappa (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 3 ρ)) := by
  have hc_eval : ∀ k : ℕ, 1 ≤ k → schwingerCoeff k 1 = 1 / (k : ℝ) := fun k hk ↦ by
    have harg : (k : ℝ) + (((1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by push_cast; ring
    have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      nth_rw 1 [← Nat.sub_add_cancel hk]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.sub_add_cancel hk]
    rw [schwingerCoeff_apply, harg, Real.Gamma_nat_eq_factorial, hfac]
    have h1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2]
  have hc1 : schwingerCoeff 1 1 = 1 := by rw [hc_eval 1 (by decide)]; norm_num
  have hc2 : schwingerCoeff 2 1 = 1 / 2 := by rw [hc_eval 2 (by decide)]; norm_num
  have hc3 : schwingerCoeff 3 1 = 1 / 3 := by rw [hc_eval 3 (by decide)]; norm_num
  have hθ : tildeTheta (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 2 ρ) =
      enhLambdaRegulator 1 2 1 ρ := by
    ext x; rw [tildeTheta_neg_one_apply, enhLambdaRegulator_apply, hc1, hc2]; ring
  have hκ : tildeKappa (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 3 ρ) =
      enhLambdaRegulator 1 3 1 ρ := by
    ext x; rw [tildeKappa_neg_one_apply, enhLambdaRegulator_apply, hc1, hc3]; ring
  rw [hθ, hκ]
  exact ⟨enhLambdaRegulator_isEnhancedOrder (by decide) (by decide) (by decide) 1 hρ,
    enhLambdaRegulator_isEnhancedOrder (by decide) (by decide) (by decide) 1 hρ⟩

end SmallMassLimit

/-! ### 3. Digamma Formula and Finite-Part Differences -/

section DigammaFormula

/-- Regularity hypotheses on a Schwinger cutoff $\rho$ justifying integration by parts and the
digamma formula `\eqref{200}` for $\gamma[\lambda_n]$. -/
structure HasSchwingerDeriv (ρ : ℝ → ℝ) : Prop where
  cutoff : IsSchwingerCutoff ρ
  differentiableOn : DifferentiableOn ℝ ρ (Ioi 0)
  integrableOn_deriv : IntegrableOn (deriv ρ) (Ioi 0)
  integrableOn_deriv_mul_log : IntegrableOn (fun u ↦ deriv ρ u * Real.log u) (Ioi 0)

private lemma deriv_smoothTransition_sub_one_eq_zero {u : ℝ} (hu : u ∉ Icc (1 : ℝ) 2) :
    deriv (fun t ↦ Real.smoothTransition (t - 1)) u = 0 := by
  by_cases h1 : u < 1
  · have heq : (fun t ↦ Real.smoothTransition (t - 1)) =ᶠ[𝓝 u] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with y (hy : y < 1)
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    simpa using heq.deriv_eq
  · push Not at h1
    have h2 : 2 < u := by by_contra hle; push Not at hle; exact hu ⟨h1, hle⟩
    have heq : (fun t ↦ Real.smoothTransition (t - 1)) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds h2] with y (hy : 2 < y)
      exact Real.smoothTransition.one_of_one_le (by linarith)
    simpa using heq.deriv_eq

/-- Concrete `HasSchwingerDeriv` witness `u ↦ Real.smoothTransition (u - 1)`. -/
theorem hasSchwingerDeriv_smoothTransition :
    HasSchwingerDeriv (fun u ↦ Real.smoothTransition (u - 1)) := by
  have hcont_d : Continuous (deriv fun u ↦ Real.smoothTransition (u - 1)) :=
    ((Real.smoothTransition.contDiff (n := 2)).comp
      (contDiff_id.sub contDiff_const)).continuous_deriv (by norm_num)
  refine ⟨isSchwingerCutoff_smoothTransition,
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp
      (differentiable_id.sub (differentiable_const 1)) |>.differentiableOn, ?_, ?_⟩
  · have hcongr : EqOn (deriv fun u ↦ Real.smoothTransition (u - 1))
        (indicator (Icc 1 2) (deriv fun u ↦ Real.smoothTransition (u - 1))) (Ioi (0 : ℝ)) :=
      fun u _ ↦ by
        by_cases hum : u ∈ Icc (1 : ℝ) 2
        · simp [hum]
        · rw [indicator_of_notMem hum, deriv_smoothTransition_sub_one_eq_zero hum]
    exact (hcont_d.continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc).integrableOn.congr_fun hcongr.symm measurableSet_Ioi
  · have hcont_prod : ContinuousOn
        (fun u ↦ deriv (fun t ↦ Real.smoothTransition (t - 1)) u * Real.log u) (Icc (1 : ℝ) 2) :=
      hcont_d.continuousOn.mul (continuousOn_log.mono fun _ hu ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
    have hcongr : EqOn (fun u ↦ deriv (fun t ↦ Real.smoothTransition (t - 1)) u * Real.log u)
        (indicator (Icc 1 2)
          (fun u ↦ deriv (fun t ↦ Real.smoothTransition (t - 1)) u * Real.log u))
        (Ioi (0 : ℝ)) := fun u _ ↦ by
      by_cases hum : u ∈ Icc (1 : ℝ) 2
      · simp [hum]
      · dsimp only
        rw [indicator_of_notMem hum, deriv_smoothTransition_sub_one_eq_zero hum, zero_mul]
    exact (hcont_prod.integrableOn_Icc.integrable_indicator
      measurableSet_Icc).integrableOn.congr_fun hcongr.symm measurableSet_Ioi

/-- Total derivative mass $\int_0^\infty \rho'(u)\,du = 1$. -/
theorem HasSchwingerDeriv.integral_deriv_eq_one {ρ : ℝ → ℝ} (hρ : HasSchwingerDeriv ρ) :
    ∫ u in Ioi (0 : ℝ), deriv ρ u = 1 := by
  let g : ℝ → ℝ := fun u ↦ if u = 0 then 0 else ρ u
  have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hcont0 : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hg0]
    exact hρ.cutoff.tendsto_zero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [g, ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne'])
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (deriv ρ u) u := fun u hu ↦
    ((hρ.differentiableOn.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
      ).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with y (hy : 0 < y); simp [g, hy.ne'])
  have htop : Tendsto g atTop (𝓝 1) := hρ.cutoff.tendsto_atTop.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [g, hu.ne'])
  simpa [g] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    hρ.integrableOn_deriv htop

/-- Substitution $y = u x^2$ `\eqref{193}` in `lambdaRegulator n ρ x` for `x > 0`. -/
theorem lambdaRegulator_eq_subst_y {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    lambdaRegulator n ρ x =
      ((n - 1).factorial : ℝ)⁻¹ *
        ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * ρ (y / x ^ 2) * Real.exp (-y) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  let f : ℝ → ℝ := fun y ↦ y ^ (n - 1) * ρ (y / x ^ 2) * Real.exp (-y)
  have hcomp := integral_comp_mul_left_Ioi f 0 hx2; rw [mul_zero, smul_eq_mul] at hcomp
  have hpow : (x ^ 2) ^ n = x ^ 2 * (x ^ 2) ^ (n - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']
  have h_eq : (∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2))) =
      ∫ u in Ioi (0 : ℝ), x ^ 2 * f (x ^ 2 * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      have hupow : u⁻¹ * u ^ n = u ^ (n - 1) := by
        nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; field_simp [hu.ne']
      dsimp only [f]; rw [mul_div_cancel_left₀ u hx2.ne', mul_comm (x ^ 2) u, mul_pow, mul_pow,
        show u⁻¹ * ρ u * (u ^ n * (x ^ 2) ^ n) = ρ u * (u⁻¹ * u ^ n) * (x ^ 2) ^ n by ring,
        hupow, hpow]; ring
  rw [lambdaRegulator_of_ne_zero n ρ hx.ne', lambdaIntegral_apply, h_eq, integral_const_mul, hcomp,
    ← mul_assoc (x ^ 2), mul_inv_cancel₀ hx2.ne', one_mul]

private lemma integrableOn_cutoff_pow_exp_neg_sq {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    IntegrableOn (fun u : ℝ ↦ |ρ u * u ^ m| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ)) := by
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  have hcont : ContinuousOn (fun u ↦ |ρ u * u ^ m| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ)) :=
    (hρ.continuousOn.mul (continuous_pow m).continuousOn).abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m ha₀).const_mul M).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
    abs_mul, abs_of_nonneg (pow_nonneg hu0.le m)]
  calc |ρ u| * u ^ m * Real.exp (-(a₀ * u)) ≤ M * (u ^ m * Real.exp (-(a₀ * u))) := by
        rw [← mul_assoc]; gcongr; exact hM u hu0

private lemma integrableOn_cutoff_pow_exp_neg_sq_param {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    (m k : ℕ) (y : ℝ) {a₀ : ℝ} (_ha₀ : 0 < a₀) (hy : a₀ ≤ y ^ 2)
    (hbd : IntegrableOn (fun u ↦ |ρ u * u ^ m| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ))) :
    IntegrableOn (fun u ↦ ρ u * u ^ m * y ^ k * Real.exp (-(u * y ^ 2))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u ↦ ρ u * u ^ m * y ^ k * Real.exp (-(u * y ^ 2))) (Ioi (0 : ℝ)) :=
    ((hρ.continuousOn.mul (continuous_pow m).continuousOn).mul continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn
  refine (hbd.const_mul (|y| ^ k)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hexp : a₀ * u ≤ u * y ^ 2 := by
    rw [mul_comm u (y ^ 2)]; exact mul_le_mul_of_nonneg_right hy hu.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |ρ u * u ^ m| * |y| ^ k * Real.exp (-(u * y ^ 2))
      ≤ |ρ u * u ^ m| * |y| ^ k * Real.exp (-(a₀ * u)) := by gcongr
    _ = |y| ^ k * (|ρ u * u ^ m| * Real.exp (-(a₀ * u))) := by ring

private lemma hasDerivAt_lambdaIntegral_pos {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lambdaRegulator n ρ)
      (((n - 1).factorial : ℝ)⁻¹ *
        ((2 * (n : ℝ)) * (∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * x ^ (2 * n - 1) *
            Real.exp (-(u * x ^ 2))) -
          2 * (∫ u in Ioi (0 : ℝ), ρ u * u ^ n * x ^ (2 * n + 1) *
            Real.exp (-(u * x ^ 2))))) x := by
  let F : ℝ → ℝ → ℝ := fun y u ↦ ρ u * u ^ (n - 1) * y ^ (2 * n) * Real.exp (-(u * y ^ 2))
  let F' : ℝ → ℝ → ℝ := fun y u ↦
    ((2 * n : ℕ) : ℝ) * (ρ u * u ^ (n - 1) * y ^ (2 * n - 1) * Real.exp (-(u * y ^ 2))) -
      2 * (ρ u * u ^ n * y ^ (2 * n + 1) * Real.exp (-(u * y ^ 2)))
  let s : Set ℝ := Ioo (x / 2) (x + 1)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  let a₀ : ℝ := (x / 2) ^ 2
  have ha₀ : 0 < a₀ := sq_pos_of_pos (by linarith)
  let R : ℝ := x + 1
  have h0 := integrableOn_cutoff_pow_exp_neg_sq hρ (n - 1) ha₀
  have h1 := integrableOn_cutoff_pow_exp_neg_sq hρ n ha₀
  have ha_le : ∀ y ∈ s, a₀ ≤ y ^ 2 := fun y hy ↦ pow_le_pow_left₀ (by linarith) hy.1.le 2
  have hx_le : a₀ ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hint_F : ∀ y ∈ s, IntegrableOn (F y) (Ioi (0 : ℝ)) := fun y hy ↦
    integrableOn_cutoff_pow_exp_neg_sq_param hρ (n - 1) (2 * n) y ha₀ (ha_le y hy) h0
  have hint1 := integrableOn_cutoff_pow_exp_neg_sq_param hρ (n - 1) (2 * n - 1) x ha₀ hx_le h0
  have hint2 := integrableOn_cutoff_pow_exp_neg_sq_param hρ n (2 * n + 1) x ha₀ hx_le h1
  let bound : ℝ → ℝ := fun u ↦ ((2 * n : ℕ) : ℝ) * R ^ (2 * n - 1) *
      (|ρ u * u ^ (n - 1)| * Real.exp (-(a₀ * u))) +
    2 * R ^ (2 * n + 1) * (|ρ u * u ^ n| * Real.exp (-(a₀ * u)))
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ s, ‖F' y u‖ ≤ bound u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) y hy ↦ ?_
    have hyR : |y| ≤ R := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2.le
    have hexp : Real.exp (-(u * y ^ 2)) ≤ Real.exp (-(a₀ * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (by rw [mul_comm u (y ^ 2)]; gcongr; exact ha_le y hy))
    have hp1 : |y ^ (2 * n - 1)| ≤ R ^ (2 * n - 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyR _
    have hp2 : |y ^ (2 * n + 1)| ≤ R ^ (2 * n + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyR _
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * n)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [bound]
    have hb1 : |ρ u * u ^ (n - 1)| * |y ^ (2 * n - 1)| * Real.exp (-(u * y ^ 2)) ≤
        |ρ u * u ^ (n - 1)| * R ^ (2 * n - 1) * Real.exp (-(a₀ * u)) := by gcongr
    have hb2 : |ρ u * u ^ n| * |y ^ (2 * n + 1)| * Real.exp (-(u * y ^ 2)) ≤
        |ρ u * u ^ n| * R ^ (2 * n + 1) * Real.exp (-(a₀ * u)) := by gcongr
    rw [← abs_mul (ρ u) (u ^ (n - 1)), ← abs_mul (ρ u) (u ^ n)]
    linarith [mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg (α := ℝ) (2 * n)),
      mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 2)]
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ s, HasDerivAt (F · u) (F' y u) y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ y _ ↦ ?_
    have hexp : HasDerivAt (fun z : ℝ ↦ -(u * z ^ 2)) (-(u * ((2 : ℕ) * y ^ (2 - 1)))) y :=
      ((hasDerivAt_pow 2 y).const_mul u).neg
    refine (((hasDerivAt_pow (2 * n) y).const_mul (ρ u * u ^ (n - 1))).mul
      ((Real.hasDerivAt_exp _).comp y hexp)).congr_deriv ?_
    simp only [Function.comp_apply, F', Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ y (2 * n), ← show u ^ (n - 1) * u = u ^ n by
      rw [← pow_succ, Nat.sub_add_cancel hn]]; simp; ring
  have key := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (eventually_of_mem hs fun y hy ↦ (hint_F y hy).aestronglyMeasurable)
    (hint_F x (mem_of_mem_nhds hs))
    (((hint1.const_mul _).sub (hint2.const_mul 2)).aestronglyMeasurable)
    h_bound ((h0.const_mul _).add (h1.const_mul _)) h_diff).2).const_mul
    (((n - 1).factorial : ℝ)⁻¹)
  rw [show (∫ u in Ioi (0 : ℝ), F' x u) = (2 * (n : ℝ)) *
      (∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2))) -
      2 * (∫ u in Ioi (0 : ℝ), ρ u * u ^ n * x ^ (2 * n + 1) * Real.exp (-(u * x ^ 2))) by
    dsimp only [F']; rw [integral_sub (hint1.const_mul _) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul, Nat.cast_mul, Nat.cast_ofNat]] at key
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
  rw [lambdaRegulator_of_ne_zero n ρ hy.ne', lambdaIntegral_apply]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  dsimp only [F]; rw [mul_pow, ← pow_mul]
  nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; field_simp [hu.ne']

/-- Derivative identity `\eqref{197}` for `lambdaRegulator n ρ` on `(0, ∞)` via integration by
parts in $u$. -/
theorem deriv_lambdaRegulator_eq {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ} (hρ : HasSchwingerDeriv ρ)
    {x : ℝ} (hx : 0 < x) :
    deriv (lambdaRegulator n ρ) x =
      -2 * x ^ (2 * n - 1) * ((n - 1).factorial : ℝ)⁻¹ *
        ∫ u in Ioi (0 : ℝ), deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  let g : ℝ → ℝ := fun u ↦ if u = 0 then 0 else ρ u * u ^ n * Real.exp (-(u * x ^ 2))
  let g' : ℝ → ℝ := fun u ↦
    deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2)) +
      ((n : ℝ) * ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2)) -
        x ^ 2 * ρ u * u ^ n * Real.exp (-(u * x ^ 2)))
  rcases hρ.cutoff.exists_bound_pos with ⟨M, _, hM⟩
  have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hcont0 : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hg0]
    have hlim : Tendsto (fun u : ℝ ↦ M * u ^ n) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : n ≠ 0)] using
        (Continuous.tendsto (by fun_prop : Continuous (fun u : ℝ ↦ M * u ^ n)) 0).mono_left
          nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne', Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
    calc |ρ u| * u ^ n * Real.exp (-(u * x ^ 2)) ≤ M * u ^ n * 1 := by
          gcongr
          · exact hM u hu
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le hx2.le))
      _ = M * u ^ n := mul_one _
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u := fun u (hu : 0 < u) ↦ by
    have hρd := (hρ.differentiableOn.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    have hexp := (Real.hasDerivAt_exp _).comp u (((hasDerivAt_id u).mul_const (x ^ 2)).neg)
    refine ((hρd.mul (hasDerivAt_pow n u)).mul hexp).congr_deriv (by
      simp only [g', Function.comp_apply, Pi.mul_apply, Pi.neg_apply, id_eq]; ring)
      |>.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hu] with y (hy : 0 < y); simp [g, hy.ne'])
  have htop : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := M * ((n + 1).factorial : ℝ) / (x ^ 2) ^ (n + 1))).div_atTop
        tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne', Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
    have hbd_exp := Real.pow_div_factorial_le_exp (u * x ^ 2) (by positivity) (n + 1)
    have h1 :
        u ^ n * Real.exp (-(u * x ^ 2)) ≤ ((n + 1).factorial : ℝ) / (x ^ 2) ^ (n + 1) / u := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hu, div_mul_eq_mul_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow, pow_succ] at hbd_exp
      nlinarith [Real.exp_pos (u * x ^ 2)]
    calc |ρ u| * u ^ n * Real.exp (-(u * x ^ 2))
        ≤ M * (u ^ n * Real.exp (-(u * x ^ 2))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hM u hu) (by positivity)
      _ ≤ M * (((n + 1).factorial : ℝ) / (x ^ 2) ^ (n + 1) / u) := by gcongr
      _ = M * ((n + 1).factorial : ℝ) / (x ^ 2) ^ (n + 1) / u := by ring
  have hint1 :
      IntegrableOn (fun u ↦ deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
    have hc : AEStronglyMeasurable (fun u ↦ u ^ n * Real.exp (-(u * x ^ 2)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_pow n).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
    have haes := (hρ.integrableOn_deriv.aestronglyMeasurable.mul hc).congr
      (ae_of_all _ fun u ↦ show _ = deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2)) by
        simp only [Pi.mul_apply]; ring)
    refine (hρ.integrableOn_deriv.norm.const_mul ((n.factorial : ℝ) / (x ^ 2) ^ n)).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hbd_exp := Real.pow_div_factorial_le_exp (u * x ^ 2) (by positivity) n
    have hle : u ^ n * Real.exp (-(u * x ^ 2)) ≤ (n.factorial : ℝ) / (x ^ 2) ^ n := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow] at hbd_exp; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hu, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, mul_assoc]
    calc |deriv ρ u| * (u ^ n * Real.exp (-(u * x ^ 2)))
        ≤ |deriv ρ u| * ((n.factorial : ℝ) / (x ^ 2) ^ n) := by gcongr
      _ = (n.factorial : ℝ) / (x ^ 2) ^ n * |deriv ρ u| := by ring
  have hint2 : IntegrableOn (fun u ↦ (n : ℝ) * ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2)))
      (Ioi (0 : ℝ)) :=
    ((integrableOn_cutoff_pow_exp_neg_sq_param hρ.cutoff (n - 1) 0 x hx2 (le_refl _)
      (integrableOn_cutoff_pow_exp_neg_sq hρ.cutoff (n - 1) hx2)).const_mul (n : ℝ)).congr
      (ae_of_all _ fun _ ↦ by simp only [pow_zero, mul_one]; ring)
  have hint3 : IntegrableOn (fun u ↦ x ^ 2 * ρ u * u ^ n * Real.exp (-(u * x ^ 2)))
      (Ioi (0 : ℝ)) :=
    ((integrableOn_cutoff_pow_exp_neg_sq_param hρ.cutoff n 0 x hx2 (le_refl _)
      (integrableOn_cutoff_pow_exp_neg_sq hρ.cutoff n hx2)).const_mul (x ^ 2)).congr
      (ae_of_all _ fun _ ↦ by simp only [pow_zero, mul_one]; ring)
  have hint23 : IntegrableOn (fun u ↦ (n : ℝ) * ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2)) -
      x ^ 2 * ρ u * u ^ n * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := hint2.sub hint3
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (hint1.add hint23) htop
  rw [hg0, sub_zero] at hftc
  have hsplit : (∫ u in Ioi (0 : ℝ), g' u) =
      (∫ u in Ioi (0 : ℝ), deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2))) +
        ((∫ u in Ioi (0 : ℝ), (n : ℝ) * ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2))) -
          ∫ u in Ioi (0 : ℝ), x ^ 2 * ρ u * u ^ n * Real.exp (-(u * x ^ 2))) := by
    dsimp only [g']; rw [integral_add hint1 hint23, integral_sub hint2 hint3]
  have hi2 : (∫ u in Ioi (0 : ℝ), (n : ℝ) * ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2))) =
      (n : ℝ) * ∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2)) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hi3 : (∫ u in Ioi (0 : ℝ), x ^ 2 * ρ u * u ^ n * Real.exp (-(u * x ^ 2))) =
      x ^ 2 * ∫ u in Ioi (0 : ℝ), ρ u * u ^ n * Real.exp (-(u * x ^ 2)) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsplit, hi2, hi3] at hftc
  have hderiv_val := (hasDerivAt_lambdaIntegral_pos hn hρ.cutoff hx).deriv
  have hj1 : (∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2))) =
      x ^ (2 * n - 1) * ∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2)) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hj2 : (∫ u in Ioi (0 : ℝ), ρ u * u ^ n * x ^ (2 * n + 1) * Real.exp (-(u * x ^ 2))) =
      x ^ (2 * n - 1) * x ^ 2 * ∫ u in Ioi (0 : ℝ), ρ u * u ^ n * Real.exp (-(u * x ^ 2)) := by
    rw [← integral_const_mul, ← pow_add, show 2 * n - 1 + 2 = 2 * n + 1 by omega]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hrel : (∫ u in Ioi (0 : ℝ), deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2))) =
      x ^ 2 * (∫ u in Ioi (0 : ℝ), ρ u * u ^ n * Real.exp (-(u * x ^ 2))) -
        (n : ℝ) * (∫ u in Ioi (0 : ℝ), ρ u * u ^ (n - 1) * Real.exp (-(u * x ^ 2))) := by
    linarith [hftc]
  rw [hderiv_val, hj1, hj2, hrel]; ring

/-- Digamma integral formula:
$\int_0^\infty y^{n-1} e^{-y} \ln y\,dy = (n - 1)! \Psi(n)$ for `1 ≤ n`. -/
theorem integral_pow_mul_exp_neg_mul_log_Ioi {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) * Real.log y =
      ((n - 1).factorial : ℝ) * Real.digamma n := by
  have hs : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq := ((Real.hasDerivAt_Gamma_of_pos hs).log (Real.Gamma_pos_of_pos hs).ne').unique
    (Real.hasDerivAt_log_Gamma fun m ↦ by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have hgam : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]; rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hint_eq : (∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * (Real.log t * Real.exp (-t))) =
      ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) * Real.log y :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [← Nat.cast_one, ← Nat.cast_sub hn, Real.rpow_natCast]; ring
  rw [hgam, hint_eq, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm] at heq
  exact heq

private lemma integrableOn_pow_exp_neg_abs_log (m : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ m * Real.exp (-y) * |Real.log y|) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ m * Real.exp (-y) * |Real.log y|) (Ioi (0 : ℝ)) :=
    ((continuousOn_pow m).mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (continuousOn_log.mono fun _ hy ↦ ne_of_gt hy).abs
  have hlog_int : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ m * Real.exp (-y) * |Real.log y|) (Ioc (0 : ℝ) 1) := by
    refine hlog_int.neg.mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hle1 : y ^ m * Real.exp (-y) ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hy.1.le hy.2)
      (Real.exp_le_one_iff.mpr (by linarith [hy.1])) (Real.exp_pos _).le zero_le_one
    have hlog_neg := Real.log_nonpos hy.1.le hy.2
    simp only [Real.norm_eq_abs, Pi.neg_apply, abs_mul, abs_of_nonneg (pow_nonneg hy.1.le m),
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonpos hlog_neg]
    linarith [mul_le_mul_of_nonneg_right hle1 (by linarith : 0 ≤ -Real.log y)]
  have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ m * Real.exp (-y) * |Real.log y|) (Ioi (1 : ℝ)) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (m + 1) one_pos).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 ≤ y := by linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0 _),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.log_nonneg hy.le), one_mul]
    calc y ^ m * Real.exp (-y) * Real.log y ≤ y ^ m * Real.exp (-y) * y := by
          gcongr; exact Real.log_le_self hy0
      _ = y ^ (m + 1) * Real.exp (-y) := by rw [pow_succ]; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integral_u_x_log_eq {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ ↦ u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x)
        (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), ‖u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x‖) ≤
        (1 / 4 : ℝ) * (∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) * |Real.log y|) +
          (1 / 4 : ℝ) * ((n - 1).factorial : ℝ) * |Real.log u| ∧
      (∫ x in Ioi (0 : ℝ), u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x) =
        (1 / 4 : ℝ) * (((n - 1).factorial : ℝ) * Real.digamma n -
          ((n - 1).factorial : ℝ) * Real.log u) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x) (Ioi (0 : ℝ)) :=
    (((continuousOn_const.mul (continuousOn_pow _)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg).continuousOn).mul
      (continuousOn_log.mono fun _ hx ↦ ne_of_gt hx))
  have hlog_int : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have hIoc : IntegrableOn (fun x : ℝ ↦
      u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x) (Ioc (0 : ℝ) 1) := by
    refine (hlog_int.neg.const_mul (u ^ n)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hle1 : x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) ≤ 1 := by
      simpa using mul_le_mul (pow_le_one₀ hx.1.le hx.2)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le (sq_nonneg x))))
        (Real.exp_pos _).le zero_le_one
    have hlog_neg := Real.log_nonpos hx.1.le hx.2
    simp only [Real.norm_eq_abs, Pi.neg_apply, abs_mul, abs_pow, abs_of_pos hu,
      abs_of_nonneg hx.1.le, abs_of_pos (Real.exp_pos _), abs_of_nonpos hlog_neg]
    calc u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * -Real.log x
        = (x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2))) * (u ^ n * -Real.log x) := by ring
      _ ≤ 1 * (u ^ n * -Real.log x) :=
          mul_le_mul_of_nonneg_right hle1 (mul_nonneg (pow_nonneg hu.le n) (by linarith))
      _ = u ^ n * -Real.log x := one_mul _
  have hIoi : IntegrableOn (fun x : ℝ ↦
      u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x) (Ioi (1 : ℝ)) := by
    refine (((integrable_pow_mul_exp_neg_sq (2 * n) hu).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul (u ^ n)).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 ≤ x := by linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu, abs_of_nonneg hx0,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.log_nonneg hx.le)]
    calc u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x
        ≤ u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * x := by
          gcongr; exact Real.log_le_self hx0
      _ = u ^ n * (x ^ (2 * n) * Real.exp (-(u * x ^ 2))) := by
          rw [← show x ^ (2 * n - 1) * x = x ^ (2 * n) by
            rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]]; ring
  have hint : IntegrableOn (fun x : ℝ ↦
      u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
  have hux_eq : ∀ x : ℝ, u * x * (u * x ^ 2) ^ (n - 1) = u ^ n * x ^ (2 * n - 1) := fun x ↦ by
    rw [mul_pow, ← pow_mul]
    calc u * x * (u ^ (n - 1) * x ^ (2 * (n - 1)))
        = (u * u ^ (n - 1)) * (x * x ^ (2 * (n - 1))) := by ring
      _ = u ^ n * x ^ (2 * n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn, ← pow_succ',
            show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hsubst : ∀ g : ℝ → ℝ,
      (∫ x in Ioi (0 : ℝ), 2 * u * x * g (u * x ^ 2)) = ∫ y in Ioi (0 : ℝ), g y := fun g ↦ by
    have h1 := integral_comp_rpow_Ioi_of_pos (g := fun w ↦ u * g (u * w)) (p := 2) (by norm_num)
    have h2 := integral_comp_mul_left_Ioi g 0 hu; rw [mul_zero, smul_eq_mul] at h2
    have h1' : (∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • (u * g (u * x ^ (2 : ℝ)))) =
        ∫ x in Ioi (0 : ℝ), 2 * u * x * g (u * x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]; ring
    rw [h1'] at h1; rw [h1, integral_const_mul, h2, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  have hiB : IntegrableOn (fun y ↦ ((1 / 4 : ℝ) * |Real.log u|) * (y ^ (n - 1) * Real.exp (-y)))
      (Ioi (0 : ℝ)) := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos).congr
        (ae_of_all _ fun _ ↦ by simp)).const_mul _
  have hgam_n : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) = ((n - 1).factorial : ℝ) := by
    simpa [one_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos
  refine ⟨hint, ?_, ?_⟩
  · let a : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * y ^ (n - 1) * Real.exp (-y) * |Real.log y - Real.log u|
    have ha_eq : (∫ x in Ioi (0 : ℝ), ‖u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) *
        Real.log x‖) = ∫ y in Ioi (0 : ℝ), a y := by
      rw [← hsubst a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hnn : 0 ≤ u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hx.le _)) (Real.exp_pos _).le
      dsimp only [a]; rw [Real.log_mul hu.ne' (pow_ne_zero 2 hx.ne'), Real.log_pow]
      push_cast; rw [show Real.log u + 2 * Real.log x - Real.log u = 2 * Real.log x by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hnn, ← hux_eq x]; ring
    have ha_aes : AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))) :=
      ((((continuousOn_const.mul (continuousOn_pow _)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).mul
        ((continuousOn_log.mono fun _ hy ↦ ne_of_gt hy).sub
          continuousOn_const).abs)).aestronglyMeasurable measurableSet_Ioi
    have hiA := (integrableOn_pow_exp_neg_abs_log (n - 1)).const_mul (1 / 4 : ℝ)
    have ha_le : ∀ y ∈ Ioi (0 : ℝ), a y ≤ (1 / 4 : ℝ) * (y ^ (n - 1) * Real.exp (-y) *
        |Real.log y|) + ((1 / 4 : ℝ) * |Real.log u|) * (y ^ (n - 1) * Real.exp (-y)) :=
      fun y (hy : 0 < y) ↦ by
        have hnn : 0 ≤ (1 / 4 : ℝ) * y ^ (n - 1) * Real.exp (-y) := by positivity
        have := mul_le_mul_of_nonneg_left (abs_sub (Real.log y) (Real.log u)) hnn
        dsimp only [a]; linarith
    have ha_int : IntegrableOn a (Ioi (0 : ℝ)) := (hiA.add hiB).mono' ha_aes (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hnn : 0 ≤ a y := by dsimp only [a]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact ha_le y hy)
    calc (∫ x in Ioi (0 : ℝ), ‖u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x‖)
        = ∫ y in Ioi (0 : ℝ), a y := ha_eq
      _ ≤ ∫ y in Ioi (0 : ℝ), ((1 / 4 : ℝ) * (y ^ (n - 1) * Real.exp (-y) * |Real.log y|) +
            ((1 / 4 : ℝ) * |Real.log u|) * (y ^ (n - 1) * Real.exp (-y))) :=
          setIntegral_mono_on ha_int (hiA.add hiB) measurableSet_Ioi ha_le
      _ = _ := by rw [integral_add hiA hiB, integral_const_mul, integral_const_mul, hgam_n]; ring
  · let s : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * y ^ (n - 1) * Real.exp (-y) * (Real.log y - Real.log u)
    have hi1 : IntegrableOn (fun y ↦ (1 / 4 : ℝ) * (y ^ (n - 1) * Real.exp (-y) * Real.log y))
        (Ioi (0 : ℝ)) :=
      ((integrableOn_pow_exp_neg_abs_log (n - 1)).const_mul (1 / 4)).mono'
        (((continuousOn_pow (n - 1)).mul (Real.continuous_exp.comp continuous_neg).continuousOn
          |>.mul (continuousOn_log.mono fun _ hy ↦ ne_of_gt hy)).const_mul _
            |>.aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
              abs_of_nonneg (pow_nonneg hy.le _), abs_of_pos (Real.exp_pos _)]
            exact le_refl _)
    have hi2 : IntegrableOn (fun y ↦ ((1 / 4 : ℝ) * Real.log u) * (y ^ (n - 1) * Real.exp (-y)))
        (Ioi (0 : ℝ)) := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos).congr
          (ae_of_all _ fun _ ↦ by simp)).const_mul _
    have hss : (∫ y in Ioi (0 : ℝ), s y) = ∫ y in Ioi (0 : ℝ), ((1 / 4 : ℝ) *
        (y ^ (n - 1) * Real.exp (-y) * Real.log y) -
        ((1 / 4 : ℝ) * Real.log u) * (y ^ (n - 1) * Real.exp (-y))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [s]; ring
    have hcongr : (∫ x in Ioi (0 : ℝ), 2 * u * x * s (u * x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        dsimp only [s]; rw [Real.log_mul hu.ne' (pow_ne_zero 2 hx.ne'), Real.log_pow]
        push_cast; rw [show Real.log u + 2 * Real.log x - Real.log u = 2 * Real.log x by ring,
          ← hux_eq x]; ring
    rw [← hcongr, hsubst s, hss, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_pow_mul_exp_neg_mul_log_Ioi hn, hgam_n]; ring

/-- Digamma evaluation `\eqref{200}` of the logarithmic finite-part functional:
$\gamma[\lambda_n] = \frac{1}{2}\left[\Psi(n) - \int_0^\infty \rho'(u)\ln u\,du\right]$. -/
theorem gammaFinitePart_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : HasSchwingerDeriv ρ) :
    gammaFinitePart (lambdaRegulator n ρ) =
      (1 / 2 : ℝ) * (Real.digamma n - ∫ u in Ioi (0 : ℝ), deriv ρ u * Real.log u) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ → ℝ → ℝ := fun x u ↦
    deriv ρ u * (u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x)
  have h_aem : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) :=
    hρ.integrableOn_deriv.aestronglyMeasurable.comp_snd.mul
      ((((measurable_snd.pow_const n).mul (measurable_fst.pow_const _)).mul
        (Real.continuous_exp.measurable.comp ((measurable_snd.mul
          (measurable_fst.pow_const 2)).neg))).mul
        (Real.measurable_log.comp measurable_fst)).aestronglyMeasurable
  have hprod : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine (integrable_prod_iff' h_aem).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        ((integral_u_x_log_eq hn hu).1.const_mul (deriv ρ u)).congr
          (ae_of_all _ fun x ↦ by dsimp [Function.uncurry, H]), ?_⟩
    let C₁ : ℝ := (1 / 4 : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * Real.exp (-y) * |Real.log y|
    let C₂ : ℝ := (1 / 4 : ℝ) * ((n - 1).factorial : ℝ)
    refine ((hρ.integrableOn_deriv.norm.const_mul C₁).add
        (hρ.integrableOn_deriv_mul_log.norm.const_mul C₂)).mono'
      (h_aem.prod_swap.norm.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcongr : (∫ x in Ioi (0 : ℝ), ‖Function.uncurry H (x, u)‖) = |deriv ρ u| *
        ∫ x in Ioi (0 : ℝ), ‖u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x‖ := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [Function.uncurry, H, Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hcongr]
    calc |deriv ρ u| * ∫ x in Ioi (0 : ℝ),
            ‖u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x‖
        ≤ |deriv ρ u| * (C₁ + C₂ * |Real.log u|) := by gcongr; exact (integral_u_x_log_eq hn hu).2.1
      _ = C₁ * |deriv ρ u| + C₂ * |deriv ρ u * Real.log u| := by rw [abs_mul]; ring
  have hx_eq : gammaFinitePart (lambdaRegulator n ρ) =
      2 * ((n - 1).factorial : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H x u := by
    rw [gammaFinitePart_def, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [deriv_lambdaRegulator_eq hn hρ hx, show (∫ u in Ioi (0 : ℝ), H x u) =
        (x ^ (2 * n - 1) * Real.log x) *
          ∫ u in Ioi (0 : ℝ), deriv ρ u * u ^ n * Real.exp (-(u * x ^ 2)) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [H]; ring]; ring
  rw [hx_eq, integral_integral_swap hprod]
  have hu_eq : (∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H x u) =
      (1 / 4 : ℝ) * ((n - 1).factorial : ℝ) *
        (Real.digamma n - ∫ u in Ioi (0 : ℝ), deriv ρ u * Real.log u) := by
    have hcongr : (∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H x u) =
        ∫ u in Ioi (0 : ℝ), ((1 / 4 : ℝ) * ((n - 1).factorial : ℝ) * Real.digamma n * deriv ρ u -
          (1 / 4 : ℝ) * ((n - 1).factorial : ℝ) * (deriv ρ u * Real.log u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [show (∫ x in Ioi (0 : ℝ), H x u) = deriv ρ u * ∫ x in Ioi (0 : ℝ),
            u ^ n * x ^ (2 * n - 1) * Real.exp (-(u * x ^ 2)) * Real.log x by
          rw [← integral_const_mul], (integral_u_x_log_eq hn hu).2.2]; ring
    rw [hcongr, integral_sub (hρ.integrableOn_deriv.const_mul _)
        (hρ.integrableOn_deriv_mul_log.const_mul _),
      integral_const_mul, integral_const_mul, hρ.integral_deriv_eq_one]; ring
  have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hu_eq]; field_simp [hfac]; ring

/-- Finite-part difference `\eqref{gammaST1}`:
$\gamma[\theta_{-2\alpha}(\cdot, 0)] - \gamma[\eta_{-2\alpha}(\cdot, 0)] = \frac{1}{2\alpha + 4}$
for `-1 ≤ α` and `HasSchwingerDeriv ρ`. -/
theorem gammaFinitePart_lambdaRegulator_diff_theta {α : ℤ} (hα : -1 ≤ α) {ρ : ℝ → ℝ}
    (hρ : HasSchwingerDeriv ρ) :
    gammaFinitePart (lambdaRegulator (α + 3).toNat ρ) -
        gammaFinitePart (lambdaRegulator (α + 2).toNat ρ) =
      1 / (2 * (α : ℝ) + 4) := by
  let n : ℕ := (α + 2).toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_cast : (n : ℝ) = (α : ℝ) + 2 := by dsimp [n]; exact_mod_cast show (n : ℤ) = α + 2 by omega
  have hne : ∀ m : ℕ, (n : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_pos (α := ℝ).mpr hn1, Nat.cast_nonneg (α := ℝ) m]
  rw [show (α + 3).toNat = n + 1 by dsimp [n]; omega,
    gammaFinitePart_lambdaRegulator (by omega : 1 ≤ n + 1) hρ,
    gammaFinitePart_lambdaRegulator hn1 hρ]
  push_cast; rw [Real.digamma_apply_add_one hne, hn_cast]
  have ha2_pos : (0 : ℝ) < (α : ℝ) + 2 := by exact_mod_cast (by omega : 0 < α + 2)
  have h2a4 : 2 * (α : ℝ) + 4 ≠ 0 := by linarith
  field_simp; ring

/-- Finite-part difference `\eqref{gammaST2}`:
$\gamma[\kappa_{-2\alpha}(\cdot, 0)] - \gamma[\eta_{-2\alpha}(\cdot, 0)] =
\frac{2\alpha + 5}{2(2+\alpha)(\alpha+3)}$ for `-1 ≤ α` and `HasSchwingerDeriv ρ`. -/
theorem gammaFinitePart_lambdaRegulator_diff_kappa {α : ℤ} (hα : -1 ≤ α) {ρ : ℝ → ℝ}
    (hρ : HasSchwingerDeriv ρ) :
    gammaFinitePart (lambdaRegulator (α + 4).toNat ρ) -
        gammaFinitePart (lambdaRegulator (α + 2).toNat ρ) =
      (2 * (α : ℝ) + 5) / (2 * ((α : ℝ) + 2) * ((α : ℝ) + 3)) := by
  let n : ℕ := (α + 2).toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_cast : (n : ℝ) = (α : ℝ) + 2 := by dsimp [n]; exact_mod_cast show (n : ℤ) = α + 2 by omega
  have hne0 : ∀ m : ℕ, (n : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_pos (α := ℝ).mpr hn1, Nat.cast_nonneg (α := ℝ) m]
  have hne1 : ∀ m : ℕ, (n : ℝ) + 1 ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_pos (α := ℝ).mpr hn1, Nat.cast_nonneg (α := ℝ) m]
  rw [show (α + 4).toNat = n + 2 by dsimp [n]; omega,
    gammaFinitePart_lambdaRegulator (by omega : 1 ≤ n + 2) hρ,
    gammaFinitePart_lambdaRegulator hn1 hρ,
    show (((n + 2 : ℕ) : ℝ)) = ((n : ℝ) + 1) + 1 by push_cast; ring,
    Real.digamma_apply_add_one hne1, Real.digamma_apply_add_one hne0, hn_cast]
  have ha2_pos : (0 : ℝ) < (α : ℝ) + 2 := by exact_mod_cast (by omega : 0 < α + 2)
  have h3a_ne : (3 : ℝ) + (α : ℝ) ≠ 0 := by linarith
  have ha3_ne : (α : ℝ) + 3 ≠ 0 := by linarith
  field_simp [h3a_ne, ha3_ne]; ring

/-- At $\alpha = 0$ (logarithmically divergent ILIs), the Schwinger proper-time limits
$\eta_0(\cdot,0) = \lambda_2$, $\theta_0(\cdot,0) = \lambda_3$, $\kappa_0(\cdot,0) = \lambda_4$
satisfy both of Wu's consistency conditions `\eqref{gamma0}`. -/
theorem spt_wuCond_zero_holds {ρ : ℝ → ℝ} (hρ : HasSchwingerDeriv ρ) :
    WuCond1 0 (lambdaRegulator 2 ρ) (lambdaRegulator 3 ρ) ∧
      WuCond2 0 (lambdaRegulator 2 ρ) (lambdaRegulator 4 ρ) := by
  have hd1 := gammaFinitePart_lambdaRegulator_diff_theta (α := 0) (by decide) hρ
  have hd2 := gammaFinitePart_lambdaRegulator_diff_kappa (α := 0) (by decide) hρ
  norm_num at hd1 hd2
  exact ⟨(wuCond1_zero_iff (isRegulator_lambdaRegulator (by decide : 1 ≤ 2) hρ.cutoff)
      (isRegulator_lambdaRegulator (by decide : 1 ≤ 3) hρ.cutoff)).mpr hd1,
    (wuCond2_zero_iff (isRegulator_lambdaRegulator (by decide : 1 ≤ 2) hρ.cutoff)
      (isRegulator_lambdaRegulator (by decide : 1 ≤ 4) hρ.cutoff)).mpr hd2⟩

/-- At $\alpha = -1$ (quadratically divergent ILIs), the finite-part constraints `\eqref{gamma2}`
fail ($1/2 \ne 1/4$ and $3/4 \ne 5/12$), so both `WuCond1 (-1)` and `WuCond2 (-1)` fail for
$\lambda_1, \lambda_2, \lambda_3$. -/
theorem not_spt_wuCond_neg_one {ρ : ℝ → ℝ} (hρ : HasSchwingerDeriv ρ) :
    ¬ WuCond1 (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 2 ρ) ∧
      ¬ WuCond2 (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 3 ρ) := by
  have hd1 := gammaFinitePart_lambdaRegulator_diff_theta (α := -1) (by decide) hρ
  have hd2 := gammaFinitePart_lambdaRegulator_diff_kappa (α := -1) (by decide) hρ
  norm_num at hd1 hd2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hEq := ((wuCond1_neg_one_iff (isRegulator_lambdaRegulator (by decide : 1 ≤ 1) hρ.cutoff)
      (isRegulator_lambdaRegulator (by decide : 1 ≤ 2) hρ.cutoff)).mp h).2; linarith
  · have hEq := ((wuCond2_neg_one_iff (isRegulator_lambdaRegulator (by decide : 1 ≤ 1) hρ.cutoff)
      (isRegulator_lambdaRegulator (by decide : 1 ≤ 3) hρ.cutoff)).mp h).2; linarith

end DigammaFormula

end Papers.arxiv_2401_10981
