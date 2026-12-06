module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, "Stability and decay rate estimates for a nonlinear dispersed flow reactor
   model with boundary control", arXiv:2411.11550, https://arxiv.org/abs/2411.11550, DOI:
   https://doi.org/10.23919/ECC65951.2025.11187013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11550.WellPosedness
public import TauCeti.Analysis.Semigroups.Similarity

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Density

/-!
# Exponential Stability and Decay Rate Estimates in Weighted `L²_ρ(0, l)`

This file formalizes Section 4.2 (`Theorem 4.3`, `Eq. (4.4)`, `Eq. (4.5)`,
`Eq. (4.6)`, Remarks 4.1–4.2, `Eq. (4.7)`, and `Eq. (4.8)`) of
`preprint.tex` (`arXiv:2411.11550`), proving exponential stability
and decay-rate bounds for both mild solutions (`IsDFTRMildSol`) and classical `C^{2,1}` solutions
(`IsDFTRClassicalSol`) of the closed-loop DFTR problem `Eq. (3.3)`–`Eq. (3.4)`:

* `dftrWeight`, `dftrWeightedMeasure`, `dftrWeightedL2`, `dftrEnergy`: exponential weight
  `ρ(x) = ρ₀ exp(-γ x)` (`Eq. (4.5)`), weighted Hilbert space `L²_ρ(0, l)`, and energy
  functional `ℰ(t) = (1/2) ∫₀ˡ ρ(x) w(x, t)² dx` (`Eq. (4.4)`).
* `dftrL2EquivWeighted`: continuous linear isomorphism `L²(0, l) ≃L[ℝ] L²_ρ(0, l)` with explicit
  two-sided norm equivalence bounds.
* `dftrWeightedSemigroup`, `dftrWeightedH2_inner_eq`, `dftrWeightedH2_inner_le`,
  `dftrWeightedContractionSemigroup`: transported DFTR semigroup on `L²_ρ(0, l)`, weighted
  integration-by-parts identity, and shifted Hilbert dissipativity
  `⟪A_ρ z, z⟫_{L²_ρ} ≤ -(γ (v - D_ax γ) / 2) ‖z‖²_{L²_ρ}` for all `γ ∈ [0, v / D_ax]`.
* `dftrTheoreticalDecayRate`, `dftrMildSol_weighted_norm_le_of_gamma`,
  `dftrMildSol_weighted_norm_le`, `dftrMildSol_norm_le`: mild-solution exponential stability in
  `L²_ρ(0, l)` and unweighted `L²(0, l)` with general rate `γ (v - D_ax γ) / 2` (Remark 4.1) and
  `γ = v / (2 D_ax)` yielding both the sharp rate `v² / (8 D_ax)` and the theoretical decay bound
  `λ_T = v² / (16 D_ax)` (`Eq. (4.7)`, `Eq. (4.8)`, Remark 4.2).
* `dftrClassicalSol_energy_hasDerivAt_le`, `dftrClassicalSol_energy_le`,
  `dftrClassicalSol_weighted_norm_le`: classical Lyapunov differential inequality `Eq. (4.6)`
  (`ℰ'(t) ≤ -(v² / (4 D_ax)) ℰ(t) ≤ -(v² / (8 D_ax)) ℰ(t)`) and Grönwall decay `Eq. (4.7)`
  without saturation clamping.

## Source correspondence

* `preprint.tex` (`arXiv:2411.11550`, Section 4.2:
  `Theorem 4.3`, `Eq. (4.4)`, `Eq. (4.5)`, `Eq. (4.6)`, Remark 4.1,
  Remark 4.2, `Eq. (4.7)`, `Eq. (4.8)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_11550

/-! ### Exponential weight, weighted `L²_ρ(0, l)`, and energy functional -/

/-- Exponential Lyapunov weight function `ρ(x) = ρ₀ exp(-γ x)` solving `Eq. (4.5)`. -/
@[nolint defsWithUnderscore]
def dftrWeight (ρ₀ γ x : ℝ) : ℝ :=
  ρ₀ * Real.exp (-γ * x)

/-- Definitional formula for `dftrWeight`. -/
theorem dftrWeight_def (ρ₀ γ x : ℝ) : dftrWeight ρ₀ γ x = ρ₀ * Real.exp (-γ * x) := (rfl)

/-- Initial condition `ρ(0) = ρ₀` from `Eq. (4.5)`. -/
@[simp]
theorem dftrWeight_zero (ρ₀ γ : ℝ) : dftrWeight ρ₀ γ 0 = ρ₀ := by
  rw [dftrWeight_def, mul_zero, Real.exp_zero, mul_one]

/-- Positivity of `dftrWeight` when `0 < ρ₀`. -/
theorem dftrWeight_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (γ x : ℝ) : 0 < dftrWeight ρ₀ γ x := by
  rw [dftrWeight_def]
  exact mul_pos hρ₀ (Real.exp_pos _)

/-- Nonnegativity of `dftrWeight` when `0 ≤ ρ₀`. -/
theorem dftrWeight_nonneg {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (γ x : ℝ) : 0 ≤ dftrWeight ρ₀ γ x := by
  rw [dftrWeight_def]
  exact mul_nonneg hρ₀ (Real.exp_nonneg _)

/-- Exact ODE `Eq. (4.5)`: `ρ'(x) = -γ ρ(x)`. -/
theorem hasDerivAt_dftrWeight (ρ₀ γ x : ℝ) :
    HasDerivAt (dftrWeight ρ₀ γ) (-γ * dftrWeight ρ₀ γ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -γ * t) (-γ) x := by
    simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' x).const_mul (-γ)
  have h2 : HasDerivAt (fun y ↦ ρ₀ * Real.exp (-γ * y)) (ρ₀ * (Real.exp (-γ * x) * -γ)) x :=
    ((Real.hasDerivAt_exp (-γ * x)).comp x h1).const_mul ρ₀
  change HasDerivAt (dftrWeight ρ₀ γ) (-γ * (ρ₀ * Real.exp (-γ * x))) x
  exact h2.congr_deriv (by ring)

/-- Global two-sided bounds on `dftrWeight` over `[0, l]` (`0 ≤ l`, `0 ≤ ρ₀`). -/
theorem dftrWeight_bounds {l ρ₀ γ : ℝ} (hρ₀ : 0 ≤ ρ₀) {x : ℝ} (hx : x ∈ Set.Icc 0 l) :
    ρ₀ * Real.exp (-|γ| * l) ≤ dftrWeight ρ₀ γ x ∧
      dftrWeight ρ₀ γ x ≤ ρ₀ * Real.exp (|γ| * l) := by
  have hl : 0 ≤ l := hx.1.trans hx.2
  have h1 : -|γ| * l ≤ -γ * x := by
    have hneg : -|γ| ≤ -γ := neg_le_neg (le_abs_self γ)
    have hmul : -γ * x ≤ |γ| * l := by
      have : |(-γ) * x| ≤ |γ| * l := by
        rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
        exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg γ)
      exact (le_abs_self _).trans this
    have hlow : -(|γ| * l) ≤ -γ * x := by
      have : |(-γ) * x| ≤ |γ| * l := by
        rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
        exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg γ)
      linarith [neg_le_of_abs_le this]
    linarith
  have h2 : -γ * x ≤ |γ| * l := by
    have : |(-γ) * x| ≤ |γ| * l := by
      rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg γ)
    exact (le_abs_self _).trans this
  rw [dftrWeight_def]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hρ₀,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hρ₀⟩

/-- Nonnegative-`γ` bounds `ρ₀ exp(-γ l) ≤ ρ(x) ≤ ρ₀` for `x ∈ [0, l]`. -/
theorem dftrWeight_bounds_of_nonneg {l ρ₀ γ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hγ : 0 ≤ γ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 l) :
    ρ₀ * Real.exp (-γ * l) ≤ dftrWeight ρ₀ γ x ∧ dftrWeight ρ₀ γ x ≤ ρ₀ := by
  rw [dftrWeight_def]
  refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hρ₀,
    mul_le_of_le_one_right hρ₀ (Real.exp_le_one_iff.mpr ?_)⟩
  · nlinarith [hx.2]
  · nlinarith [hx.1]

/-- Weighted Lebesgue measure `ρ(x) dx` on `(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrWeightedMeasure (l ρ₀ γ : ℝ) : Measure ℝ :=
  (volume.restrict (dftrOpen l : Set ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (dftrWeight ρ₀ γ x))

/-- Weighted Hilbert space `L²_ρ(0, l)` used in Theorem 3 and `Eq. (4.4)`. -/
@[nolint defsWithUnderscore]
abbrev dftrWeightedL2 (l ρ₀ γ : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (dftrWeightedMeasure l ρ₀ γ)

/-- Theoretical exponential decay-rate lower bound `λ_T = v² / (16 D_ax)` from
`Eq. (4.8)`. -/
@[nolint defsWithUnderscore]
def dftrTheoreticalDecayRate (v Dax : ℝ) : ℝ :=
  v ^ 2 / (16 * Dax)

/-- Definitional formula for `dftrTheoreticalDecayRate`. -/
theorem dftrTheoreticalDecayRate_def (v Dax : ℝ) :
    dftrTheoreticalDecayRate v Dax = v ^ 2 / (16 * Dax) := (rfl)

/-- Energy functional `ℰ(t) = (1 / 2) ∫₀ˡ ρ(x) w(x, t)² dx` from `Eq. (4.4)`. -/
@[nolint defsWithUnderscore]
def dftrEnergy (l ρ₀ γ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..l, dftrWeight ρ₀ γ x * w x t ^ 2

/-- Definitional formula for `dftrEnergy`. -/
theorem dftrEnergy_def (l ρ₀ γ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    dftrEnergy l ρ₀ γ w t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..l, dftrWeight ρ₀ γ x * w x t ^ 2 :=
  (rfl)

/-- Nonnegativity of `dftrEnergy` when `0 ≤ l` and `0 ≤ ρ₀`. -/
theorem dftrEnergy_nonneg {l ρ₀ γ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 ≤ ρ₀) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ dftrEnergy l ρ₀ γ w t := by
  rw [dftrEnergy_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl fun x _ ↦ ?_)
  exact mul_nonneg (dftrWeight_nonneg hρ₀ γ x) (sq_nonneg _)

/-! ### Norm equivalence and isomorphism `L²(0, l) ≃L[ℝ] L²_ρ(0, l)` -/

private lemma dftrWeightedMeasure_le_smul (l : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (γ : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      dftrWeightedMeasure l ρ₀ γ ≤ ENNReal.ofReal c • volume.restrict (dftrOpen l : Set ℝ) := by
  let B : ℝ := max (ρ₀ * Real.exp (|γ| * max l 0)) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B, hB, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [dftrWeightedMeasure, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  calc ∫⁻ x in s, ENNReal.ofReal (dftrWeight ρ₀ γ x) ∂volume.restrict (dftrOpen l : Set ℝ)
      ≤ ∫⁻ _ in s, ENNReal.ofReal B ∂volume.restrict (dftrOpen l : Set ℝ) := by
        refine setLIntegral_mono_ae' hs ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
          with x hx _
        have hxI : x ∈ Set.Ioo 0 l := coe_dftrOpen l ▸ hx
        have hle := (dftrWeight_bounds (γ := γ) hρ₀ (Ioo_subset_Icc_self hxI)).2
        have hexp : Real.exp (|γ| * l) ≤ Real.exp (|γ| * max l 0) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left l 0) (abs_nonneg γ))
        exact ENNReal.ofReal_le_ofReal
          ((hle.trans (mul_le_mul_of_nonneg_left hexp hρ₀)).trans (le_max_left _ _))
    _ = ENNReal.ofReal B * volume.restrict (dftrOpen l : Set ℝ) s := setLIntegral_const s _

private lemma volume_le_smul_dftrWeightedMeasure {l ρ₀ : ℝ} (_hl : 0 ≤ l) (hρ₀ : 0 < ρ₀)
    (γ : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      volume.restrict (dftrOpen l : Set ℝ) ≤ ENNReal.ofReal c • dftrWeightedMeasure l ρ₀ γ := by
  let low : ℝ := ρ₀ * Real.exp (-|γ| * l)
  have hlow : 0 < low := mul_pos hρ₀ (Real.exp_pos _)
  refine ⟨low⁻¹, inv_pos.mpr hlow, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [dftrWeightedMeasure, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  calc volume.restrict (dftrOpen l : Set ℝ) s
      = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume.restrict (dftrOpen l : Set ℝ) :=
        by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal low⁻¹ * ENNReal.ofReal (dftrWeight ρ₀ γ x)
          ∂volume.restrict (dftrOpen l : Set ℝ) := by
        refine setLIntegral_mono_ae' hs ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
          with x hx _
        have hxI : x ∈ Set.Ioo 0 l := coe_dftrOpen l ▸ hx
        have hge := (dftrWeight_bounds (γ := γ) hρ₀.le (Ioo_subset_Icc_self hxI)).1
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlow.le)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [← div_eq_inv_mul]
          exact (one_le_div hlow).mpr hge)
    _ = ENNReal.ofReal low⁻¹ * ∫⁻ x in s, ENNReal.ofReal (dftrWeight ρ₀ γ x)
          ∂volume.restrict (dftrOpen l : Set ℝ) :=
        lintegral_const_mul' (ENNReal.ofReal low⁻¹) _ ENNReal.ofReal_ne_top

private lemma dftrWeightedMeasure_ae_eq_iff {l ρ₀ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (γ : ℝ)
    {f g : ℝ → ℝ} :
    f =ᵐ[dftrWeightedMeasure l ρ₀ γ] g ↔ f =ᵐ[volume.restrict (dftrOpen l : Set ℝ)] g := by
  have hac1 : dftrWeightedMeasure l ρ₀ γ ≪ volume.restrict (dftrOpen l : Set ℝ) :=
    withDensity_absolutelyContinuous _ _
  obtain ⟨c, _, hc⟩ := volume_le_smul_dftrWeightedMeasure hl hρ₀ γ
  have hac2 : volume.restrict (dftrOpen l : Set ℝ) ≪ dftrWeightedMeasure l ρ₀ γ :=
    Measure.absolutelyContinuous_of_le_smul hc
  exact ⟨fun h ↦ hac2.ae_eq h, fun h ↦ hac1.ae_eq h⟩

/-- Bounded linear equivalence `L²(0, l) ≃L[ℝ] L²_ρ(0, l)` induced by mutual boundedness of
`dftrWeightedMeasure l ρ₀ γ` and Lebesgue measure on `(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrL2EquivWeighted {l ρ₀ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (γ : ℝ) :
    dftrL2 l ≃L[ℝ] dftrWeightedL2 l ρ₀ γ :=
  let c₁ := (dftrWeightedMeasure_le_smul l hρ₀.le γ).choose
  let hc₁ := (dftrWeightedMeasure_le_smul l hρ₀.le γ).choose_spec
  let c₂ := (volume_le_smul_dftrWeightedMeasure hl hρ₀ γ).choose
  let hc₂ := (volume_le_smul_dftrWeightedMeasure hl hρ₀ γ).choose_spec
  let fwd := MeasureTheory.Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₁.2
  let bwd := MeasureTheory.Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₂.2
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun f ↦ by
      apply Lp.ext
      have h1 : (bwd (fwd f) : ℝ → ℝ) =ᵐ[volume.restrict (dftrOpen l : Set ℝ)] (fwd f : ℝ → ℝ) :=
        MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₂.2 (fwd f)
      have h2 : (fwd f : ℝ → ℝ) =ᵐ[volume.restrict (dftrOpen l : Set ℝ)] (f : ℝ → ℝ) :=
        (dftrWeightedMeasure_ae_eq_iff hl hρ₀ γ).mp
          (MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₁.2 f)
      exact h1.trans h2
    right_inv := fun g ↦ by
      apply Lp.ext
      have h1 : (fwd (bwd g) : ℝ → ℝ) =ᵐ[dftrWeightedMeasure l ρ₀ γ] (bwd g : ℝ → ℝ) :=
        MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₁.2 (bwd g)
      have h2 : (bwd g : ℝ → ℝ) =ᵐ[dftrWeightedMeasure l ρ₀ γ] (g : ℝ → ℝ) :=
        (dftrWeightedMeasure_ae_eq_iff hl hρ₀ γ).mpr
          (MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc₂.2 g)
      exact h1.trans h2
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Almost-everywhere representative equality for `dftrL2EquivWeighted` with respect to Lebesgue
measure on `(0, l)`. -/
theorem dftrL2EquivWeighted_ae_eq {l ρ₀ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (γ : ℝ)
    (f : dftrL2 l) :
    (dftrL2EquivWeighted hl hρ₀ γ f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] f := by
  have hac : (dftrL2EquivWeighted hl hρ₀ γ f : ℝ → ℝ) =ᵐ[dftrWeightedMeasure l ρ₀ γ] f :=
    MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top _ f
  rw [← coe_dftrOpen]
  exact (dftrWeightedMeasure_ae_eq_iff hl hρ₀ γ).mp hac

/-- Almost-everywhere representative equality for `(dftrL2EquivWeighted).symm` with respect to
Lebesgue measure on `(0, l)`. -/
theorem dftrL2EquivWeighted_symm_ae_eq {l ρ₀ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (γ : ℝ)
    (g : dftrWeightedL2 l ρ₀ γ) :
    ((dftrL2EquivWeighted hl hρ₀ γ).symm g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] g := by
  rw [← coe_dftrOpen]
  exact MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top _ g

/-- Inner product in `dftrWeightedL2` expressed as a `dftrWeight`-weighted Lebesgue integral over
`(0, l)`. -/
theorem dftrWeightedL2_inner_eq {l ρ₀ γ : ℝ} (hρ₀ : 0 < ρ₀)
    (u v : dftrWeightedL2 l ρ₀ γ) :
    ⟪u, v⟫_ℝ = ∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x * (u x * v x) := by
  rw [MeasureTheory.L2.inner_def]
  have hρ_meas : AEMeasurable (dftrWeight ρ₀ γ) (volume.restrict (dftrOpen l : Set ℝ)) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aemeasurable)
  have hρ_nn : 0 ≤ᵐ[volume.restrict (dftrOpen l : Set ℝ)] dftrWeight ρ₀ γ :=
    Filter.Eventually.of_forall fun _ ↦ dftrWeight_nonneg hρ₀.le γ _
  change (∫ x, ⟪u x, v x⟫_ℝ ∂((volume.restrict (dftrOpen l : Set ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (dftrWeight ρ₀ γ x)))) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn, coe_dftrOpen]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, Real.inner_apply]

/-- Explicit squared-norm identity in `dftrWeightedL2` in terms of `dftrL2`. -/
theorem dftrWeightedL2_norm_sq_eq {l ρ₀ γ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (u : dftrL2 l) :
    ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ^ 2 =
      ∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x * (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dftrWeightedL2_inner_eq hρ₀]
  refine integral_congr_ae ?_
  filter_upwards [dftrL2EquivWeighted_ae_eq hl hρ₀ γ u] with x hx
  rw [hx, sq]

/-- When `w(·, t)` is continuous on `[0, l]` and agrees a.e. with `u : dftrL2 l`,
`dftrEnergy l ρ₀ γ w t = (1 / 2) * ‖dftrL2EquivWeighted hl.le hρ₀ γ u‖²`. -/
theorem dftrEnergy_eq_half_norm_sq {l ρ₀ γ : ℝ} (hl : 0 < l) (hρ₀ : 0 < ρ₀) {w : ℝ → ℝ → ℝ}
    {t : ℝ} {u : dftrL2 l} (hu : (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] fun x ↦ w x t) :
    dftrEnergy l ρ₀ γ w t = (1 / 2 : ℝ) * ‖dftrL2EquivWeighted hl.le hρ₀ γ u‖ ^ 2 := by
  rw [dftrEnergy_def, dftrWeightedL2_norm_sq_eq hl.le hρ₀ u,
    intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  rw [hx]

/-- Two-sided norm equivalence between `L²(0, l)` and `L²_ρ(0, l)` when `0 ≤ l`, `0 < ρ₀`,
`0 ≤ γ`: `√(ρ₀ exp(-γ l)) ‖u‖_{L²} ≤ ‖e u‖_{L²_ρ} ≤ √ρ₀ ‖u‖_{L²}`. -/
theorem dftrWeightedL2_norm_bounds {l ρ₀ γ : ℝ} (hl : 0 ≤ l) (hρ₀ : 0 < ρ₀) (hγ : 0 ≤ γ)
    (u : dftrL2 l) :
    Real.sqrt (ρ₀ * Real.exp (-γ * l)) * ‖u‖ ≤ ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ∧
      ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ≤ Real.sqrt ρ₀ * ‖u‖ := by
  have hint_u : IntegrableOn (fun x ↦ (u x) ^ 2) (Set.Ioo 0 l) volume :=
    (Lp.memLp u).integrable_sq
  have hint_w : IntegrableOn (fun x ↦ dftrWeight ρ₀ γ x * (u x) ^ 2) (Set.Ioo 0 l) volume := by
    refine (hint_u.const_mul ρ₀).mono' ?_ ?_
    · have hc : Continuous (dftrWeight ρ₀ γ) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact hc.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).pow 2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hle := (dftrWeight_bounds_of_nonneg hρ₀.le hγ (Ioo_subset_Icc_self hx)).2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (dftrWeight_nonneg hρ₀.le γ x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hu_sq : ‖u‖ ^ 2 = ∫ x in Set.Ioo 0 l, (u x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    change (∫ x in Set.Ioo 0 l, ⟪u x, u x⟫_ℝ) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.inner_apply, sq]
  have hw_sq := dftrWeightedL2_norm_sq_eq (γ := γ) hl hρ₀ u
  have hlo_sq : ρ₀ * Real.exp (-γ * l) * ‖u‖ ^ 2 ≤ ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ^ 2 := by
    rw [hw_sq, hu_sq, ← integral_const_mul]
    refine setIntegral_mono_on (hint_u.const_mul _) hint_w measurableSet_Ioo fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (dftrWeight_bounds_of_nonneg hρ₀.le hγ (Ioo_subset_Icc_self hx)).1 (sq_nonneg _)
  have hhi_sq : ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ^ 2 ≤ ρ₀ * ‖u‖ ^ 2 := by
    rw [hw_sq, hu_sq, ← integral_const_mul]
    refine setIntegral_mono_on hint_w (hint_u.const_mul ρ₀) measurableSet_Ioo fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (dftrWeight_bounds_of_nonneg hρ₀.le hγ (Ioo_subset_Icc_self hx)).2 (sq_nonneg _)
  have hlo : (Real.sqrt (ρ₀ * Real.exp (-γ * l)) * ‖u‖) ^ 2 ≤
      ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hρ₀.le (Real.exp_nonneg _))]
  have hhi : ‖dftrL2EquivWeighted hl hρ₀ γ u‖ ^ 2 ≤ (Real.sqrt ρ₀ * ‖u‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hρ₀.le]
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hlo,
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hhi⟩

/-! ### Weighted semigroup, weighted IBP, and shifted dissipativity -/

/-- Weighted semigroup `S_ρ(t) := e ∘ S(t) ∘ e⁻¹` on `L²_ρ(0, l)` obtained by similarity transport
of `dftrSemigroup hl Dax v α`. -/
@[nolint defsWithUnderscore]
def dftrWeightedSemigroup {l Dax v α ρ₀ : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (γ : ℝ) :
    StronglyContinuousSemigroup (dftrWeightedL2 l ρ₀ γ) :=
  (dftrSemigroup hl hDax hv hα).similar (dftrL2EquivWeighted hl.le hρ₀ γ)

/-- Definitional formula for `dftrWeightedSemigroup`. -/
theorem dftrWeightedSemigroup_def {l Dax v α ρ₀ : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (γ : ℝ) :
    dftrWeightedSemigroup hl hDax hv hα hρ₀ γ =
      (dftrSemigroup hl hDax hv hα).similar (dftrL2EquivWeighted hl.le hρ₀ γ) := (rfl)

/-- **Weighted integration-by-parts identity**: for every `ξ ∈ dftrH2Submodule hl Dax v α`, the
weighted inner product `∫₀ˡ ρ(x) (D_ax ξ'' - v ξ') ξ dx` equals
`-(v (1/2 - α) + D_ax γ / 2) ρ₀ ξ(0)² - ((v - D_ax γ) / 2) ρ(l) ξ(l)² - D_ax ∫₀ˡ ρ (ξ')² -
(γ (v - D_ax γ) / 2) ∫₀ˡ ρ ξ²`.
At `γ = v / (2 D_ax)` this yields the energy inequality in the proof of Theorem 4.3. -/
theorem dftrWeightedH2_inner_eq {l Dax v α ρ₀ γ : ℝ} (hl : 0 < l) (hv : v ≠ 0) {ξ : dftrH2 l}
    (hξ : ξ ∈ dftrH2Submodule hl Dax v α) :
    ∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
        ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ s 1 -
          v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) *
          TauCeti.Wkp.value 2 ξ s) =
      -(v * (1 / 2 - α) + Dax * γ / 2) * ρ₀ * (dftrVal0 hl ξ) ^ 2 -
        ((v - Dax * γ) / 2) * dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 -
        Dax * (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) -
        (γ * (v - Dax * γ) / 2) *
          (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s * (TauCeti.Wkp.value 2 ξ s) ^ 2) := by
  let u₁ : TauCeti.W1p volume (dftrOpen l) 2 := TauCeti.Wkp.firstOrder 1 ξ
  let u₂ : TauCeti.W1p volume (dftrOpen l) 2 := TauCeti.Wkp.derivW1pL 0 l 2 ξ
  let f : ℝ → ℝ := fun s ↦ TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s)
  let g : ℝ → ℝ := fun s ↦ TauCeti.W1p.intervalRepresentativeL hl u₂ (Set.projIcc 0 l hl.le s)
  let ρ : ℝ → ℝ := dftrWeight ρ₀ γ
  have hu₁_val : (TauCeti.W1p.value u₁ : ℝ → ℝ) = (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) := by
    rw [show u₁ = TauCeti.Wkp.firstOrder 1 ξ from rfl, TauCeti.Wkp.value_firstOrder 1 ξ]
  have hu₁_grad : TauCeti.W1p.gradient u₁ = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) := by
    rw [show u₁ = TauCeti.Wkp.firstOrder 1 ξ from rfl, TauCeti.Wkp.firstOrder_one ξ]
  have hu₂_val : TauCeti.W1p.value u₂ = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) :=
    TauCeti.Wkp.value_derivW1pL ξ
  have hf_ae : (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] f := by
    rw [← hu₁_val]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl u₁
  have hg_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 l)] g := by
    rw [← hu₂_val]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl u₂
  have hg2_ae := TauCeti.Wkp.gradient_derivW1pL_ae ξ
  have hf_ac : AbsolutelyContinuousOnInterval f 0 l :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hl u₁
  have hg_ac : AbsolutelyContinuousOnInterval g 0 l :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hl u₂
  have hρ_cd : ContDiff ℝ 1 ρ :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  have hρ_ac : AbsolutelyContinuousOnInterval ρ 0 l :=
    hρ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hf_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 l → HasDerivAt f (TauCeti.W1p.gradient u₁ s) s :=
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hl u₁
  have hg_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 l → HasDerivAt g (TauCeti.W1p.gradient u₂ s) s :=
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hl u₂
  have hf_cont : Continuous f :=
    (TauCeti.W1p.intervalRepresentativeL hl u₁).continuous.comp continuous_projIcc
  have hg_cont : Continuous g :=
    (TauCeti.W1p.intervalRepresentativeL hl u₂).continuous.comp continuous_projIcc
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_0 : f 0 = dftrVal0 hl ξ := by
    simp only [f, Set.projIcc_of_mem hl.le (left_mem_Icc.mpr hl.le)]
    exact (dftrVal0_eq hl ξ).symm
  have hf_l : f l = dftrValL hl ξ := by
    simp only [f, Set.projIcc_of_mem hl.le (right_mem_Icc.mpr hl.le)]
    exact (dftrValL_eq hl ξ).symm
  have hg_0 : g 0 = dftrDeriv0 hl ξ := by
    simp only [g, Set.projIcc_of_mem hl.le (left_mem_Icc.mpr hl.le)]
    rw [dftrDeriv0_eq hl ξ, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hg_l : g l = dftrDerivL hl ξ := by
    simp only [g, Set.projIcc_of_mem hl.le (right_mem_Icc.mpr hl.le)]
    rw [dftrDerivL_eq hl ξ, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have h_fg_ae : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] g := by
    rw [hu₁_grad]
    exact hg_ae
  have h_ibp2 :
      ∫ s in (0 : ℝ)..l, (ρ s * f s) * TauCeti.W1p.gradient u₂ s =
        (ρ l * f l) * g l - (ρ 0 * f 0) * g 0 -
          ∫ s in (0 : ℝ)..l, (-γ * ρ s * f s + ρ s * TauCeti.W1p.gradient u₁ s) * g s := by
    have hρf_ac : AbsolutelyContinuousOnInterval (fun s ↦ ρ s * f s) 0 l := hρ_ac.mul hf_ac
    have hρf_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 l →
        HasDerivAt (fun t ↦ ρ t * f t)
          (-γ * ρ s * f s + ρ s * TauCeti.W1p.gradient u₁ s) s := by
      filter_upwards [hf_deriv] with s hs hmem
      have hd := (hasDerivAt_dftrWeight ρ₀ γ s).mul (hs hmem)
      exact hd
    exact hρf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hρf_deriv hg_deriv
  have h_ibp1 :
      ∫ s in (0 : ℝ)..l, ρ s * (2 * (f s * TauCeti.W1p.gradient u₁ s)) =
        ρ l * (f l * f l) - ρ 0 * (f 0 * f 0) -
          ∫ s in (0 : ℝ)..l, (-γ * ρ s) * (f s * f s) := by
    have hff_ac : AbsolutelyContinuousOnInterval (fun s ↦ f s * f s) 0 l := hf_ac.mul hf_ac
    have hρ_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 l → HasDerivAt ρ (-γ * ρ s) s :=
      Filter.Eventually.of_forall fun s _ ↦ hasDerivAt_dftrWeight ρ₀ γ s
    have hff_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 l →
        HasDerivAt (fun t ↦ f t * f t) (2 * (f s * TauCeti.W1p.gradient u₁ s)) s := by
      filter_upwards [hf_deriv] with s hs hmem
      have hd := (hs hmem).mul (hs hmem)
      convert hd using 1
      ring
    exact hρ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hff_ac hρ_deriv hff_deriv
  have h_eq1 : (∫ s in (0 : ℝ)..l, (ρ s * f s) * g s) =
      ∫ s in (0 : ℝ)..l, (ρ s * f s) * TauCeti.W1p.gradient u₁ s := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [h_fg_ae] with s hs
    rw [hs]
  have h_fg_int : IntervalIntegrable (fun s ↦ ρ s * f s * g s) volume 0 l :=
    ((hρ_cont.mul hf_cont).mul hg_cont).intervalIntegrable 0 l
  have h_gg_int : IntervalIntegrable (fun s ↦ ρ s * (g s) ^ 2) volume 0 l :=
    (hρ_cont.mul (hg_cont.pow 2)).intervalIntegrable 0 l
  have h_ff_int : IntervalIntegrable (fun s ↦ ρ s * (f s) ^ 2) volume 0 l :=
    (hρ_cont.mul (hf_cont.pow 2)).intervalIntegrable 0 l
  have h_ibp2' :
      ∫ s in (0 : ℝ)..l, (ρ s * f s) * TauCeti.W1p.gradient u₂ s =
        ρ l * f l * g l - ρ 0 * f 0 * g 0 +
          γ * (∫ s in (0 : ℝ)..l, ρ s * f s * g s) -
          ∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2 := by
    have hrhs : (∫ s in (0 : ℝ)..l, (-γ * ρ s * f s + ρ s * TauCeti.W1p.gradient u₁ s) * g s) =
        -γ * (∫ s in (0 : ℝ)..l, ρ s * f s * g s) + ∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2 := by
      have hcongr1 : (∫ s in (0 : ℝ)..l,
            (-γ * ρ s * f s + ρ s * TauCeti.W1p.gradient u₁ s) * g s) =
          ∫ s in (0 : ℝ)..l, (-γ * (ρ s * f s * g s) + ρ s * (g s) ^ 2) := by
        rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [h_fg_ae] with s hs
        rw [hs]
        ring
      rw [hcongr1, intervalIntegral.integral_add (h_fg_int.const_mul (-γ)) h_gg_int,
        intervalIntegral.integral_const_mul]
    rw [h_ibp2, hrhs]
    ring
  have h_ibp1' :
      2 * (∫ s in (0 : ℝ)..l, ρ s * f s * g s) =
        ρ l * (f l) ^ 2 - ρ 0 * (f 0) ^ 2 + γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2) := by
    have hlhs : (∫ s in (0 : ℝ)..l, ρ s * (2 * (f s * TauCeti.W1p.gradient u₁ s))) =
        2 * (∫ s in (0 : ℝ)..l, ρ s * f s * g s) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hl.le,
        intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [h_fg_ae] with s hs
      rw [hs]
      ring
    have hrhs : (∫ s in (0 : ℝ)..l, (-γ * ρ s) * (f s * f s)) =
        -γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext s
      ring
    rw [hlhs, hrhs] at h_ibp1
    rw [h_ibp1]
    ring
  have h_lhs_eq :
      (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
          ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ s 1 -
            v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) *
            TauCeti.Wkp.value 2 ξ s)) =
        Dax * (∫ s in (0 : ℝ)..l, (ρ s * f s) * TauCeti.W1p.gradient u₂ s) -
          v * (∫ s in (0 : ℝ)..l, ρ s * f s * g s) := by
    have h_int2 : IntegrableOn (fun s ↦ (ρ s * f s) * TauCeti.W1p.gradient u₂ s)
        (Set.Ioo 0 l) volume := by
      have h1 : MemLp (fun s ↦ ρ s * f s) 2 (volume.restrict (Set.Ioo 0 l)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact (hρ_cont.mul hf_cont).continuousOn
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have h2 : MemLp (TauCeti.W1p.gradient u₂ : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 l)) := by
        simpa only [coe_dftrOpen] using Lp.memLp (TauCeti.W1p.gradient u₂)
      exact h1.integrable_mul h2
    have h_int1 : IntegrableOn (fun s ↦ ρ s * f s * g s) (Set.Ioo 0 l) volume :=
      ((hρ_cont.mul hf_cont).mul hg_cont).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub (h_int2.const_mul Dax)
      (h_int1.const_mul v)]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hg_ae, hg2_ae] with s hsf hsg hsg2
    rw [hsf, hsg, hsg2]
    dsimp only [ρ]
    ring
  have h_rhs1 : (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) =
      ∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with s hs
    rw [hs]
  have h_rhs0 : (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s * (TauCeti.Wkp.value 2 ξ s) ^ 2) =
      ∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with s hs
    rw [hs]
  rw [mem_dftrH2Submodule_iff] at hξ
  have hbc0 : Dax * dftrDeriv0 hl ξ = v * (1 - α) * dftrVal0 hl ξ := by
    have h1 := congrArg (· * v) hξ.1.symm
    have h2 : (Dax / v) * dftrDeriv0 hl ξ * v = Dax * dftrDeriv0 hl ξ := by field_simp
    linarith [h1, h2]
  rw [h_lhs_eq, h_ibp2', h_rhs1, h_rhs0, hf_0, hf_l, hg_0, hg_l, hξ.2, mul_zero, zero_sub]
  have h_fg_sub : (∫ s in (0 : ℝ)..l, ρ s * f s * g s) =
      (ρ l * (dftrValL hl ξ) ^ 2 - ρ 0 * (dftrVal0 hl ξ) ^ 2 +
        γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2 := by
    rw [← hf_l, ← hf_0]
    linarith [h_ibp1']
  rw [h_fg_sub]
  have hρ0_val : ρ 0 = ρ₀ := dftrWeight_zero ρ₀ γ
  have hρl_val : ρ l = dftrWeight ρ₀ γ l := rfl
  rw [hρ0_val, hρl_val]
  calc Dax * (-(ρ₀ * dftrVal0 hl ξ * dftrDeriv0 hl ξ) +
          γ * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
            γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2) -
          ∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2) -
        v * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
          γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2)
      = -(ρ₀ * dftrVal0 hl ξ * (Dax * dftrDeriv0 hl ξ)) +
          Dax * γ * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
            γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2) -
          Dax * (∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2) -
          v * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
            γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2) := by ring
    _ = -(ρ₀ * dftrVal0 hl ξ * (v * (1 - α) * dftrVal0 hl ξ)) +
          Dax * γ * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
            γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2) -
          Dax * (∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2) -
          v * ((dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 - ρ₀ * (dftrVal0 hl ξ) ^ 2 +
            γ * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2)) / 2) := by rw [hbc0]
    _ = -(v * (1 / 2 - α) + Dax * γ / 2) * ρ₀ * (dftrVal0 hl ξ) ^ 2 -
          ((v - Dax * γ) / 2) * dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 -
          Dax * (∫ s in (0 : ℝ)..l, ρ s * (g s) ^ 2) -
          (γ * (v - Dax * γ) / 2) * (∫ s in (0 : ℝ)..l, ρ s * (f s) ^ 2) := by ring

/-- Weighted inner-product inequality for `dftrWeightedH2_inner_eq` when `D_ax ≥ 0`, `v > 0`,
`α ≤ 1 / 2`, `0 < ρ₀`, and `0 ≤ γ ≤ v / D_ax`. -/
theorem dftrWeightedH2_inner_le {l Dax v α ρ₀ γ : ℝ} (hl : 0 < l) (hDax : 0 ≤ Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (hγ0 : 0 ≤ γ) (hγ1 : Dax * γ ≤ v)
    {ξ : dftrH2 l} (hξ : ξ ∈ dftrH2Submodule hl Dax v α) :
    ∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
        ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ s 1 -
          v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) *
          TauCeti.Wkp.value 2 ξ s) ≤
      -(γ * (v - Dax * γ) / 2) *
        (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s * (TauCeti.Wkp.value 2 ξ s) ^ 2) := by
  rw [dftrWeightedH2_inner_eq hl hv.ne' hξ]
  have h1 : 0 ≤ (v * (1 / 2 - α) + Dax * γ / 2) * ρ₀ * (dftrVal0 hl ξ) ^ 2 := by
    have : 0 ≤ v * (1 / 2 - α) + Dax * γ / 2 :=
      add_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hα))
        (div_nonneg (mul_nonneg hDax hγ0) two_pos.le)
    exact mul_nonneg (mul_nonneg this hρ₀.le) (sq_nonneg _)
  have h2 : 0 ≤ ((v - Dax * γ) / 2) * dftrWeight ρ₀ γ l * (dftrValL hl ξ) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) two_pos.le)
      (dftrWeight_nonneg hρ₀.le γ l)) (sq_nonneg _)
  have h3 : 0 ≤ Dax * (∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) :=
    mul_nonneg hDax
      (integral_nonneg fun s ↦ mul_nonneg (dftrWeight_nonneg hρ₀.le γ s) (sq_nonneg _))
  linarith

private lemma linearPMap_apply_eq_of_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {T₁ T₂ : E →ₗ.[ℝ] F} (hT : T₁ = T₂)
    {x y : E} (hxy : x = y) (hx : x ∈ T₁.domain) (hy : y ∈ T₂.domain) :
    T₁ ⟨x, hx⟩ = T₂ ⟨y, hy⟩ := by
  subst hT hxy
  rfl

/-- Shifted Hilbert dissipativity of the generator `A_ρ` of `dftrWeightedSemigroup` in `L²_ρ(0, l)`
for any `γ ∈ [0, v / D_ax]`:
`⟪A_ρ z, z⟫_{L²_ρ} ≤ -(γ (v - D_ax γ) / 2) ‖z‖²_{L²_ρ}`. -/
theorem dftrWeightedSemigroup_generator_inner_le {l Dax v α ρ₀ γ : ℝ} (hl : 0 < l)
    (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (hγ0 : 0 ≤ γ)
    (hγ1 : Dax * γ ≤ v)
    (z : (dftrWeightedSemigroup hl hDax hv hα hρ₀ γ).generator.domain) :
    ⟪(dftrWeightedSemigroup hl hDax hv hα hρ₀ γ).generator z,
        (z : dftrWeightedL2 l ρ₀ γ)⟫_ℝ ≤
      -(γ * (v - Dax * γ) / 2) * ‖(z : dftrWeightedL2 l ρ₀ γ)‖ ^ 2 := by
  let S := dftrSemigroup hl hDax hv hα
  let e := dftrL2EquivWeighted hl.le hρ₀ γ
  have hz_mem : (z : dftrWeightedL2 l ρ₀ γ) ∈ (S.similar e).domain := by
    rw [← (S.similar e).generator_domain]
    exact z.property
  have hy_mem : e.symm (z : dftrWeightedL2 l ρ₀ γ) ∈ S.domain :=
    (S.mem_similar_domain_iff e (z : dftrWeightedL2 l ρ₀ γ)).mp hz_mem
  have hy_dom : e.symm (z : dftrWeightedL2 l ρ₀ γ) ∈ (dftrOperator hl Dax v α).domain := by
    rwa [← dftrSemigroup_generator hl hDax hv hα, S.generator_domain]
  have hz_gen : (dftrWeightedSemigroup hl hDax hv hα hρ₀ γ).generator z =
      e (dftrOperator hl Dax v α ⟨e.symm (z : dftrWeightedL2 l ρ₀ γ), hy_dom⟩) := by
    change (S.similar e).generator z = _
    have hsim := S.similar_generator_apply e hz_mem
    have hsub : (S.similar e).generator z =
        (S.similar e).generator ⟨(z : dftrWeightedL2 l ρ₀ γ), by
          rw [(S.similar e).generator_domain]; exact hz_mem⟩ := rfl
    rw [hsub, hsim]
    congr 1
    have hgen_eq : S.generator = dftrOperator hl Dax v α := dftrSemigroup_generator hl hDax hv hα
    exact linearPMap_apply_eq_of_eq hgen_eq rfl
      (by rw [S.generator_domain]; exact hy_mem) hy_dom
  have hy_dom' : e.symm (z : dftrWeightedL2 l ρ₀ γ) ∈ dftrDomain hl Dax v α :=
    dftrOperator_domain hl Dax v α ▸ hy_dom
  obtain ⟨ξ, hξ_mem, hval⟩ := (mem_dftrDomain_iff hl Dax v α _).mp hy_dom'
  have hξ : ξ ∈ dftrH2Submodule hl Dax v α := (mem_dftrH2Submodule_iff hl Dax v α ξ).mpr hξ_mem
  have hdom_ξ : TauCeti.Wkp.value 2 ξ ∈ (dftrOperator hl Dax v α).domain :=
    dftrOperator_domain hl Dax v α ▸
      (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, hξ_mem, rfl⟩
  have hop_eq : dftrOperator hl Dax v α ⟨e.symm (z : dftrWeightedL2 l ρ₀ γ), hy_dom⟩ =
      dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hdom_ξ⟩ := by
    congr 1
    exact Subtype.ext hval.symm
  rw [hz_gen, hop_eq, dftrWeightedL2_inner_eq hρ₀, ← real_inner_self_eq_norm_sq,
    dftrWeightedL2_inner_eq hρ₀]
  have hz_ae : ((z : dftrWeightedL2 l ρ₀ γ) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) := by
    filter_upwards [dftrL2EquivWeighted_symm_ae_eq hl.le hρ₀ γ (z : dftrWeightedL2 l ρ₀ γ)]
      with s hs
    rw [← hs, hval]
  have he_op_ae :
      (e (dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hdom_ξ⟩) : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo 0 l)]
        fun s ↦ Dax * TauCeti.Wkp.iteratedGradient 1 ξ s 1 -
          v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s :=
    (dftrL2EquivWeighted_ae_eq hl.le hρ₀ γ _).trans
      (dftrOperator_apply_value_ae hl Dax v α hξ hdom_ξ)
  have hlhs_congr :
      (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
          ((e (dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hdom_ξ⟩) : ℝ → ℝ) x *
            (z : dftrWeightedL2 l ρ₀ γ) x)) =
        ∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s *
          ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ s 1 -
            v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) *
            TauCeti.Wkp.value 2 ξ s) := by
    refine integral_congr_ae ?_
    filter_upwards [he_op_ae, hz_ae] with s hs1 hs2
    rw [hs1, hs2]
  have hrhs_congr :
      (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
          ((z : dftrWeightedL2 l ρ₀ γ) x * (z : dftrWeightedL2 l ρ₀ γ) x)) =
        ∫ s in Set.Ioo 0 l, dftrWeight ρ₀ γ s * (TauCeti.Wkp.value 2 ξ s) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hz_ae] with s hs
    rw [hs, sq]
  rw [hlhs_congr, hrhs_congr]
  exact dftrWeightedH2_inner_le hl hDax.le hv hα hρ₀ hγ0 hγ1 hξ

/-- Contraction semigroup structure on `L²_ρ(0, l)` for `0 ≤ γ ≤ v / D_ax` (`dftrWeightedSemigroup`
via Lumer--Phillips and generator uniqueness). -/
@[nolint defsWithUnderscore]
def dftrWeightedContractionSemigroup {l Dax v α ρ₀ γ : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (hγ0 : 0 ≤ γ) (hγ1 : Dax * γ ≤ v) :
    ContractionSemigroup (dftrWeightedL2 l ρ₀ γ) :=
  let S_w := dftrWeightedSemigroup hl hDax hv hα hρ₀ γ
  let A_w := S_w.generator
  have h_diss : IsDissipative A_w := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro z
    have hle := dftrWeightedSemigroup_generator_inner_le hl hDax hv hα hρ₀ hγ0 hγ1 z
    have hnonpos : -(γ * (v - Dax * γ) / 2) * ‖(z : dftrWeightedL2 l ρ₀ γ)‖ ^ 2 ≤ 0 := by
      have : 0 ≤ γ * (v - Dax * γ) / 2 :=
        div_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ1)) two_pos.le
      nlinarith [sq_nonneg ‖(z : dftrWeightedL2 l ρ₀ γ)‖]
    exact hle.trans hnonpos
  have h_range : Function.Surjective
      fun z : A_w.domain ↦ (1 : ℝ) • (z : dftrWeightedL2 l ρ₀ γ) - A_w z := by
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    intro y
    obtain ⟨⟨x, hx⟩, hxe⟩ := dftrOperator_subScalar_surjective hl hDax hv hα zero_lt_one (e.symm y)
    have hxS : x ∈ (dftrSemigroup hl hDax hv hα).domain := by
      rw [← (dftrSemigroup hl hDax hv hα).generator_domain, dftrSemigroup_generator hl hDax hv hα]
      exact hx
    have hex_dom : e x ∈ S_w.domain := by
      change e x ∈ ((dftrSemigroup hl hDax hv hα).similar e).domain
      rwa [StronglyContinuousSemigroup.mem_similar_domain_iff, e.symm_apply_apply]
    have hex_gen : e x ∈ A_w.domain := by
      rwa [S_w.generator_domain]
    refine ⟨⟨e x, hex_gen⟩, ?_⟩
    have hsim : A_w ⟨e x, hex_gen⟩ =
        e ((dftrSemigroup hl hDax hv hα).generator ⟨x, by
          rw [(dftrSemigroup hl hDax hv hα).generator_domain]; exact hxS⟩) := by
      have h1 := (dftrSemigroup hl hDax hv hα).similar_generator_apply e hex_dom
      have hlhs : A_w ⟨e x, hex_gen⟩ =
          ((dftrSemigroup hl hDax hv hα).similar e).generator
            ⟨e x, by rw [StronglyContinuousSemigroup.generator_domain]; exact hex_dom⟩ :=
        linearPMap_apply_eq_of_eq rfl rfl hex_gen _
      have hrhs : (dftrSemigroup hl hDax hv hα).generator
            ⟨e.symm (e x), by
              rw [(dftrSemigroup hl hDax hv hα).generator_domain]
              exact ((dftrSemigroup hl hDax hv hα).mem_similar_domain_iff e (e x)).mp hex_dom⟩ =
          (dftrSemigroup hl hDax hv hα).generator ⟨x, by
            rw [(dftrSemigroup hl hDax hv hα).generator_domain]; exact hxS⟩ :=
        linearPMap_apply_eq_of_eq rfl (e.symm_apply_apply x) _ _
      rw [hlhs, h1, hrhs]
    have hgen_eq : (dftrSemigroup hl hDax hv hα).generator ⟨x, by
          rw [(dftrSemigroup hl hDax hv hα).generator_domain]; exact hxS⟩ =
        dftrOperator hl Dax v α ⟨x, hx⟩ :=
      linearPMap_apply_eq_of_eq (dftrSemigroup_generator hl hDax hv hα) rfl _ hx
    dsimp only
    have hsub : x - dftrOperator hl Dax v α ⟨x, hx⟩ = e.symm y := by
      simpa only [one_smul] using hxe
    rw [hsim, hgen_eq, one_smul, ← map_sub, hsub, e.apply_symm_apply]
  have h_mdiss : IsMDissipative A_w := h_diss.isMDissipative zero_lt_one h_range
  have h_dense : Dense (A_w.domain : Set (dftrWeightedL2 l ρ₀ γ)) := by
    rw [S_w.generator_domain]
    exact S_w.dense_domain
  h_mdiss.yosidaLimitSemigroup h_dense

/-- The underlying `StronglyContinuousSemigroup` of `dftrWeightedContractionSemigroup` coincides
with `dftrWeightedSemigroup`. -/
theorem dftrWeightedContractionSemigroup_eq {l Dax v α ρ₀ γ : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) (hγ0 : 0 ≤ γ) (hγ1 : Dax * γ ≤ v) :
    (dftrWeightedContractionSemigroup hl hDax hv hα hρ₀ hγ0 hγ1).toStronglyContinuousSemigroup =
      dftrWeightedSemigroup hl hDax hv hα hρ₀ γ := by
  refine StronglyContinuousSemigroup.eq_of_generator_eq ?_
  exact IsMDissipative.yosidaLimitSemigroup_generator _ _

/-! ### Exponential stability of mild solutions (`Theorem 4.3` and Remarks 4.1–4.2) -/

/-- Weighted reaction operator `r_ρ(z) = e (r (e⁻¹ z))` on `L²_ρ(0, l)` is dissipative at `0`:
`⟪r_ρ(z), z⟫_{L²_ρ} ≤ 0` for `k ≥ 0`, `n ≥ 0`, `M ≥ 0`. -/
private theorem dftrWeightedReaction_inner_nonpos {l ρ₀ γ k n M : ℝ} (hl : 0 < l)
    (hρ₀ : 0 < ρ₀) (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (z : dftrWeightedL2 l ρ₀ γ) :
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    ⟪e (dftrReaction l k n M hn Cbar hC (e.symm z)), z⟫_ℝ ≤ 0 := by
  intro e
  rw [dftrWeightedL2_inner_eq hρ₀]
  refine integral_nonpos_of_ae ?_
  have hr_ae := dftrReaction_ae_eq (k := k) (M := M) hn hC (e.symm z)
  have he_ae := (dftrL2EquivWeighted_ae_eq hl.le hρ₀ γ
    (dftrReaction l k n M hn Cbar hC (e.symm z))).trans hr_ae
  have hz_ae := dftrL2EquivWeighted_symm_ae_eq hl.le hρ₀ γ z
  filter_upwards [he_ae, hz_ae] with x hx1 hx2
  rw [hx1, ← hx2, dftrReactionFun_def]
  have hpt : (e.symm z x) *
      (k * (posRpow (Cbar x) n - posRpow (sat M (e.symm z x) + Cbar x) n)) ≤ 0 := by
    have hpt_eq :
        e.symm z x * (k * (posRpow (Cbar x) n - posRpow (sat M (e.symm z x) + Cbar x) n)) =
          -k * ((e.symm z x - 0) *
            (posRpow (sat M (e.symm z x) + Cbar x) n -
              posRpow (sat M 0 + Cbar x) n)) := by
      rw [sat_zero hM, zero_add]
      ring
    rw [hpt_eq]
    have hmono : Monotone (fun y : ℝ ↦ posRpow (sat M y + Cbar x) n) :=
      fun a b hab ↦ posRpow_monotone hn (add_le_add (sat_monotone M hab) le_rfl)
    have hprod : 0 ≤ (e.symm z x - 0) *
        (posRpow (sat M (e.symm z x) + Cbar x) n - posRpow (sat M 0 + Cbar x) n) := by
      rcases le_total (e.symm z x) 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono h))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hprod
  rw [show dftrWeight ρ₀ γ x *
      (k * (posRpow (Cbar x) n - posRpow (sat M (e.symm z x) + Cbar x) n) * e.symm z x) =
    dftrWeight ρ₀ γ x *
      (e.symm z x * (k * (posRpow (Cbar x) n - posRpow (sat M (e.symm z x) + Cbar x) n))) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (dftrWeight_nonneg hρ₀.le γ x) hpt

/-- **Remark 4.1 (`Theorem 4.3` for general `γ ∈ [0, v / D_ax]`)**: any mild solution `ξ`
of `Eq. (3.6)` on `[0, T]` satisfies exponential decay in `L²_ρ(0, l)` with rate
`γ (v - D_ax γ) / 2`. -/
theorem dftrMildSol_weighted_norm_le_of_gamma {l Dax v α ρ₀ γ k n M T : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : Dax * γ ≤ v) (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} {hC : ContinuousOn Cbar (Set.Icc 0 l)}
    {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l}
    (hξ : IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ) :
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    ∀ t ∈ Set.Icc 0 T,
      ‖e (ξ t)‖ ≤ Real.exp (-(γ * (v - Dax * γ) / 2) * t) * ‖e ξ₀‖ := by
  intro e
  let Sw_c := dftrWeightedContractionSemigroup hl hDax hv hα hρ₀ hγ0 hγ1
  let fw : ℝ → dftrWeightedL2 l ρ₀ γ → dftrWeightedL2 l ρ₀ γ :=
    fun _ z ↦ e (dftrReaction l k n M hn Cbar hC (e.symm z))
  let y : ℝ → dftrWeightedL2 l ρ₀ γ := fun t ↦ e (ξ t)
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := e.continuous.comp_continuousOn hξ.continuousOn
  have hfw_cont : ContinuousOn (fun s ↦ fw s (y s)) (Set.Icc 0 T) := by
    have heq : Set.EqOn (fun s ↦ fw s (y s))
        (fun s ↦ e (dftrReaction l k n M hn Cbar hC (ξ s))) (Set.Icc 0 T) := fun s _ ↦ by
      dsimp only [fw, y]
      rw [e.symm_apply_apply]
    have hcont :=
      (e.continuous.comp (dftrReaction_continuous (k := k) (M := M) hl hn hC)).comp_continuousOn
        hξ.continuousOn
    exact hcont.congr heq
  have hy_mild : SemilinearEvolution.IsSemilinearMildSolution Sw_c.toStronglyContinuousSemigroup fw
      T (e ξ₀) y := by
    refine SemilinearEvolution.isSemilinearMildSolution_of_continuousOn hy_cont hfw_cont
      fun t ht ↦ ?_
    rw [dftrWeightedContractionSemigroup_eq, dftrWeightedSemigroup_def]
    have hξ_du := ((isDFTRMildSol_iff_integral hl hDax hv hα).mp hξ).2 t ht
    have hint_orig := hξ_du.1
    rw [StronglyContinuousSemigroup.duhamel_apply,
      StronglyContinuousSemigroup.similar_realOperator_apply, e.symm_apply_apply]
    have hcongr_int : (∫ s in Set.Ioc 0 t,
          ((dftrSemigroup hl hDax hv hα).similar e).realOperator (t - s) (fw s (y s))) =
        ∫ s in Set.Ioc 0 t,
          e ((dftrSemigroup hl hDax hv hα).realOperator (t - s)
            (dftrReaction l k n M hn Cbar hC (ξ s))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [fw, y]
      rw [StronglyContinuousSemigroup.similar_realOperator_apply, e.symm_apply_apply,
        e.symm_apply_apply]
    have hcomp : (∫ s in Set.Ioc 0 t,
          e ((dftrSemigroup hl hDax hv hα).realOperator (t - s)
            (dftrReaction l k n M hn Cbar hC (ξ s)))) =
        e (∫ s in Set.Ioc 0 t,
          (dftrSemigroup hl hDax hv hα).realOperator (t - s)
            (dftrReaction l k n M hn Cbar hC (ξ s))) := by
      simpa only [ContinuousLinearEquiv.coe_coe] using
        e.toContinuousLinearMap.integral_comp_comm hint_orig
    rw [hcongr_int, hcomp, ← map_add]
    change e (ξ t) = _
    rw [hξ_du.2]
  have hlam : 0 ≤ γ * (v - Dax * γ) / 2 :=
    div_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ1)) two_pos.le
  have hgen_diss : ∀ z : Sw_c.toStronglyContinuousSemigroup.generator.domain,
      ⟪Sw_c.toStronglyContinuousSemigroup.generator z, (z : dftrWeightedL2 l ρ₀ γ)⟫_ℝ ≤
        -(γ * (v - Dax * γ) / 2) * ‖(z : dftrWeightedL2 l ρ₀ γ)‖ ^ 2 := by
    intro z
    have hSw_eq : Sw_c.toStronglyContinuousSemigroup = dftrWeightedSemigroup hl hDax hv hα hρ₀ γ :=
      dftrWeightedContractionSemigroup_eq hl hDax hv hα hρ₀ hγ0 hγ1
    have hgen_eq := congrArg StronglyContinuousSemigroup.generator hSw_eq
    have hz_dom : (z : dftrWeightedL2 l ρ₀ γ) ∈
        (dftrWeightedSemigroup hl hDax hv hα hρ₀ γ).generator.domain := by
      rw [← hgen_eq]
      exact z.property
    have hact := linearPMap_apply_eq_of_eq hgen_eq rfl z.property hz_dom
    rw [hact]
    exact dftrWeightedSemigroup_generator_inner_le hl hDax hv hα hρ₀ hγ0 hγ1
      ⟨(z : dftrWeightedL2 l ρ₀ γ), hz_dom⟩
  have hfw_diss : ∀ s ∈ Set.Icc 0 T, ⟪fw s (y s), y s⟫_ℝ ≤ 0 := fun s _ ↦
    dftrWeightedReaction_inner_nonpos hl hρ₀ hk hn hM hC (y s)
  exact SemilinearEvolution.IsSemilinearMildSolution.norm_le_exp_neg hlam hT hgen_diss hy_mild
    hfw_cont hfw_diss

/-- **`Theorem 4.3`, Remark 4.2, `Eq. (4.7)`, and `Eq. (4.8)` for
mild solutions**: with the weight choice `γ = v / (2 D_ax)` (`ρ₀ > 0`), any mild solution `ξ` of
`Eq. (3.6)` satisfies both the sharp decay bound `‖e(ξ(t))‖_{L²_ρ} ≤ exp(-(v² / (8 D_ax)) t)
‖e ξ₀‖_{L²_ρ}` and the paper's theoretical bound
`‖e(ξ(t))‖_{L²_ρ} ≤ exp(-λ_T t) ‖e ξ₀‖_{L²_ρ}` where `λ_T = v² / (16 D_ax)`. -/
theorem dftrMildSol_weighted_norm_le {l Dax v α ρ₀ k n M T : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} {hC : ContinuousOn Cbar (Set.Icc 0 l)}
    {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l}
    (hξ : IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ) :
    let γ : ℝ := v / (2 * Dax)
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    ∀ t ∈ Set.Icc 0 T,
      ‖e (ξ t)‖ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖e ξ₀‖ ∧
        ‖e (ξ t)‖ ≤ Real.exp (-(dftrTheoreticalDecayRate v Dax) * t) * ‖e ξ₀‖ := by
  intro γ e t ht
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : Dax * γ ≤ v := by
    dsimp only [γ]
    rw [show Dax * (v / (2 * Dax)) = v / 2 by field_simp]
    linarith
  have hmain := dftrMildSol_weighted_norm_le_of_gamma hl hDax hv hα hρ₀ hγ0 hγ1 hk hn hM hT hξ t ht
  have hrate : γ * (v - Dax * γ) / 2 = v ^ 2 / (8 * Dax) := by
    dsimp only [γ]
    field_simp
    ring
  rw [hrate] at hmain
  refine ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
  rw [dftrTheoreticalDecayRate_def]
  have hle : v ^ 2 / (16 * Dax) ≤ v ^ 2 / (8 * Dax) := by
    have h8 : 0 < 8 * Dax := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [inv_pos.mpr h8, mul_inv_cancel₀ h8.ne',
      show (16 * Dax)⁻¹ = (1 / 2 : ℝ) * (8 * Dax)⁻¹ by field_simp; ring]
  nlinarith [ht.1]

/-- **Literal unclamped `Theorem 4.3` for mild solutions**: whenever `0 ≤ M` and
`∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`, any mild solution of `Eq. (3.6)` for the literal unclamped
reaction operator `dftrReactionRaw` satisfies the same `L²_ρ` decay bounds. -/
theorem dftrMildSolRaw_weighted_norm_le {l Dax v α ρ₀ k n M T : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} {hC : ContinuousOn Cbar (Set.Icc 0 l)}
    {hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x} {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l}
    (hξ : IsDFTRMildSolRaw hl hDax hv hα k n M hn hM Cbar hC hC_lb T ξ₀ ξ) :
    let γ : ℝ := v / (2 * Dax)
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    ∀ t ∈ Set.Icc 0 T,
      ‖e (ξ t)‖ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖e ξ₀‖ ∧
        ‖e (ξ t)‖ ≤ Real.exp (-(dftrTheoreticalDecayRate v Dax) * t) * ‖e ξ₀‖ :=
  dftrMildSol_weighted_norm_le hl hDax hv hα hρ₀ hk hn hM hT
    ((isDFTRMildSolRaw_iff_isDFTRMildSol hl hDax hv hα).mp hξ)

/-- Exponential stability of mild solutions in the unweighted space `L²(0, l)` deduced via the
norm equivalence of `L²(0, l)` and `L²_ρ(0, l)`. -/
theorem dftrMildSol_norm_le {l Dax v α k n M T : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} {hC : ContinuousOn Cbar (Set.Icc 0 l)}
    {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l}
    (hξ : IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖ξ t‖ ≤ Real.exp (v * l / (4 * Dax)) * Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖ξ₀‖ := by
  intro t ht
  let γ : ℝ := v / (2 * Dax)
  have hγ0 : 0 ≤ γ := by positivity
  have hdec := (dftrMildSol_weighted_norm_le hl hDax hv hα zero_lt_one hk hn hM hT hξ t ht).1
  have hb1 := (dftrWeightedL2_norm_bounds hl.le zero_lt_one hγ0 (ξ t)).1
  have hb0 := (dftrWeightedL2_norm_bounds hl.le zero_lt_one hγ0 ξ₀).2
  have hsqrt : Real.sqrt (1 * Real.exp (-γ * l)) * Real.exp (v * l / (4 * Dax)) = 1 := by
    rw [one_mul, ← Real.exp_half, ← Real.exp_add]
    have hzero : -γ * l / 2 + v * l / (4 * Dax) = 0 := by
      dsimp only [γ]
      field_simp
      ring
    rw [hzero, Real.exp_zero]
  have hmul :=
    calc Real.sqrt (1 * Real.exp (-γ * l)) * ‖ξ t‖
        ≤ ‖dftrL2EquivWeighted hl.le zero_lt_one γ (ξ t)‖ := hb1
      _ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖dftrL2EquivWeighted hl.le zero_lt_one γ ξ₀‖ :=
          hdec
      _ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * (Real.sqrt 1 * ‖ξ₀‖) :=
          mul_le_mul_of_nonneg_left hb0 (Real.exp_nonneg _)
      _ = Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖ξ₀‖ := by rw [Real.sqrt_one, one_mul]
  calc ‖ξ t‖
      = Real.exp (v * l / (4 * Dax)) * (Real.sqrt (1 * Real.exp (-γ * l)) * ‖ξ t‖) := by
        rw [← mul_assoc, mul_comm (Real.exp (v * l / (4 * Dax))), hsqrt, one_mul]
    _ ≤ Real.exp (v * l / (4 * Dax)) * (Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖ξ₀‖) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
    _ = Real.exp (v * l / (4 * Dax)) * Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖ξ₀‖ := by ring

/-! ### Classical energy inequality `Eq. (4.6)` and Grönwall decay -/

private lemma hasDerivAt_extension_to_endpoints {l t₁ t₂ : ℝ} (hl : 0 < l)
    {w wt : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂))
    (hwt : ContinuousOn (Function.uncurry wt) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂))
    (hderiv : ∀ x ∈ Set.Ioo 0 l, ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt (fun s ↦ w x s) (wt x t) t)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 l) (ht : t ∈ Set.Ioo t₁ t₂) :
    HasDerivAt (fun s ↦ w x s) (wt x t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hwt_at :
      ContinuousWithinAt (Function.uncurry wt) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂) (x, t) :=
    hwt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩
  obtain ⟨δ₁, hδ₁, hwt_close⟩ := Metric.continuousWithinAt_iff.mp hwt_at ε hε
  let δ : ℝ := min (δ₁ / 2) (min (t - t₁) (t₂ - t))
  have hδpos : 0 < δ := lt_min (half_pos hδ₁) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with τ hτ
  have hδ_le_half : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδ_le_min : δ ≤ min (t - t₁) (t₂ - t) := min_le_right _ _
  have hδ1 : δ ≤ t - t₁ := hδ_le_min.trans (min_le_left _ _)
  have hδ2 : δ ≤ t₂ - t := hδ_le_min.trans (min_le_right _ _)
  have hτ_Ioo : τ ∈ Set.Ioo t₁ t₂ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h_uIcc_Ioo : Set.uIcc t τ ⊆ Set.Ioo t₁ t₂ := fun σ hσ ↦ by
    have hσ' : σ ∈ Set.Icc (min t τ) (max t τ) := hσ
    exact ⟨lt_of_lt_of_le (lt_min ht.1 hτ_Ioo.1) hσ'.1,
      lt_of_le_of_lt hσ'.2 (max_lt ht.2 hτ_Ioo.2)⟩
  have h_seq : ∃ y : ℕ → ℝ, (∀ m : ℕ, y m ∈ Set.Ioo 0 l) ∧ Tendsto y atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp (by rw [closure_Ioo hl.ne]; exact hx)
  obtain ⟨y, hy_mem, hy_lim⟩ := h_seq
  have h_ineq : ∀ᶠ m : ℕ in atTop,
      ‖w (y m) τ - w (y m) t - (τ - t) • wt x t‖ ≤ ε * ‖τ - t‖ := by
    filter_upwards [hy_lim (Metric.ball_mem_nhds x (half_pos hδ₁))] with m hm
    let g : ℝ → ℝ := fun σ ↦ w (y m) σ - (σ - t) * wt x t
    have hg_deriv : ∀ σ ∈ Set.uIcc t τ,
        HasDerivWithinAt g (wt (y m) σ - wt x t) (Set.uIcc t τ) σ := fun σ hσ ↦ by
      have hd1 := (hderiv (y m) (hy_mem m) σ (h_uIcc_Ioo hσ)).hasDerivWithinAt
        (s := Set.uIcc t τ)
      have hd2 :=
        (((hasDerivAt_id' σ).sub_const t).smul_const (wt x t)).hasDerivWithinAt
          (s := Set.uIcc t τ)
      have hd := hd1.sub hd2
      simp only [smul_eq_mul, one_mul] at hd
      exact hd
    have hg_bound : ∀ σ ∈ Set.uIcc t τ, ‖wt (y m) σ - wt x t‖ ≤ ε := fun σ hσ ↦ by
      rw [← dist_eq_norm]
      have hdist_y : dist (y m) x < δ₁ / 2 := hm
      have hdist_σ : dist σ t < δ₁ / 2 := by
        rw [Real.dist_eq]
        have habs : |σ - t| ≤ |τ - t| := by
          rcases le_total t τ with hle | hle
          · rw [Set.uIcc_of_le hle] at hσ
            rw [abs_of_nonneg (sub_nonneg.mpr hσ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hσ.2]
          · rw [Set.uIcc_of_ge hle] at hσ
            rw [abs_of_nonpos (sub_nonpos.mpr hσ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hσ.1]
        have hτ_lt : |τ - t| < δ₁ / 2 := by
          rw [abs_lt]
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact habs.trans_lt hτ_lt
      have hdist_p : dist (y m, σ) (x, t) < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (hdist_y.trans (half_lt_self hδ₁)) (hdist_σ.trans (half_lt_self hδ₁))
      change dist (Function.uncurry wt (y m, σ)) (Function.uncurry wt (x, t)) ≤ ε
      exact (hwt_close ⟨Ioo_subset_Icc_self (hy_mem m), Ioo_subset_Icc_self (h_uIcc_Ioo hσ)⟩
        hdist_p).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_uIcc t τ) left_mem_uIcc right_mem_uIcc
    simpa only [g, sub_self, zero_mul, sub_zero, smul_eq_mul,
      show ∀ a b c : ℝ, a - b - c = a - c - b by intros; ring] using hmvt
  have hlim_lhs : Tendsto (fun m ↦ ‖w (y m) τ - w (y m) t - (τ - t) • wt x t‖) atTop
      (𝓝 ‖w x τ - w x t - (τ - t) • wt x t‖) := by
    have hp1 : Tendsto (fun m ↦ (y m, τ)) atTop (𝓝[Set.Icc 0 l ×ˢ Set.Icc t₁ t₂] (x, τ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦
        ⟨Ioo_subset_Icc_self (hy_mem m), Ioo_subset_Icc_self hτ_Ioo⟩⟩
      rw [nhds_prod_eq]
      exact hy_lim.prodMk tendsto_const_nhds
    have hp2 : Tendsto (fun m ↦ (y m, t)) atTop (𝓝[Set.Icc 0 l ×ˢ Set.Icc t₁ t₂] (x, t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦
        ⟨Ioo_subset_Icc_self (hy_mem m), Ioo_subset_Icc_self ht⟩⟩
      rw [nhds_prod_eq]
      exact hy_lim.prodMk tendsto_const_nhds
    have hw1 : Tendsto (fun m ↦ w (y m) τ) atTop (𝓝 (w x τ)) :=
      (hw (x, τ) ⟨hx, Ioo_subset_Icc_self hτ_Ioo⟩).tendsto.comp hp1
    have hw2 : Tendsto (fun m ↦ w (y m) t) atTop (𝓝 (w x t)) :=
      (hw (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩).tendsto.comp hp2
    exact ((hw1.sub hw2).sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim_lhs h_ineq

private noncomputable def dftrClassicalWt (l Dax v k n : ℝ) (Cbar : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  Dax * iteratedDerivWithin 2 (fun y ↦ w y s) (Set.Icc 0 l) x -
    v * derivWithin (fun y ↦ w y s) (Set.Icc 0 l) x +
    k * (Cbar x) ^ n - k * (w x s + Cbar x) ^ n

private lemma dftrClassicalWt_eq_interior {l Dax v k n : ℝ} (hl : 0 < l) {Cbar : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s x : ℝ} (hcd : ContDiffOn ℝ 2 (fun y ↦ w y s) (Set.Icc 0 l))
    (hx : x ∈ Set.Ioo 0 l) :
    dftrClassicalWt l Dax v k n Cbar w x s =
      Dax * iteratedDeriv 2 (fun y ↦ w y s) x - v * deriv (fun y ↦ w y s) x +
        k * (Cbar x) ^ n - k * (w x s + Cbar x) ^ n := by
  have hmem : Set.Icc 0 l ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd1 : derivWithin (fun y ↦ w y s) (Set.Icc 0 l) x = deriv (fun y ↦ w y s) x :=
    ((hcd.contDiffAt hmem).differentiableAt (by norm_num)).derivWithin
      (uniqueDiffOn_Icc hl x (Ioo_subset_Icc_self hx))
  have hd2 : iteratedDerivWithin 2 (fun y ↦ w y s) (Set.Icc 0 l) x =
      iteratedDeriv 2 (fun y ↦ w y s) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hl) (hcd.contDiffAt hmem)
      (Ioo_subset_Icc_self hx)
  rw [dftrClassicalWt, hd1, hd2]

private lemma continuousOn_slice_left {s t : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) {y : ℝ} (hy : y ∈ t) :
    ContinuousOn (fun x ↦ f x y) s :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩

/-- **Differential energy inequality `Eq. (4.6)` for classical `C^{2,1}` DFTR solutions**:
along any nonnegative classical solution `w` of `Eq. (3.3)`–`Eq. (3.4)`,
`ℰ(t) = (1/2) ∫₀ˡ ρ(x) w(x, t)² dx` is differentiable on `(0, T)` with derivative bounded by
`-(γ (v - D_ax γ)) ℰ(t)`, and for `γ = v / (2 D_ax)`,
`ℰ'(t) ≤ -(v² / (4 D_ax)) ℰ(t) ≤ -(v² / (8 D_ax)) ℰ(t)`. -/
theorem dftrClassicalSol_energy_hasDerivAt_le {l Dax v k n T α ρ₀ γ : ℝ}
    (hl : 0 < l) (hDax : 0 ≤ Dax) (hv : 0 < v) (hα : α ≤ 1 / 2)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hρ₀ : 0 < ρ₀) (hγ0 : 0 ≤ γ) (hγ1 : Dax * γ ≤ v)
    {Cbar : ℝ → ℝ} (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x)
    {w : ℝ → ℝ → ℝ} (hw : IsDFTRClassicalSol l Dax v k n T Cbar w (dftrFeedbackControl α w))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Ioo 0 T))
    (hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        Dax * iteratedDerivWithin 2 (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 -
          v * derivWithin (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 + k * (Cbar p.1) ^ n -
          k * (w p.1 p.2 + Cbar p.1) ^ n)
      (Set.Icc 0 l ×ˢ Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hsum_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x) :
    ∃ E' : ℝ, HasDerivAt (dftrEnergy l ρ₀ γ w) E' t ∧
      E' ≤ -(γ * (v - Dax * γ)) * dftrEnergy l ρ₀ γ w t := by
  have hw' := (isDFTRClassicalSol_iff l Dax v k n T Cbar w (dftrFeedbackControl α w)).mp hw
  have hwt_full : ContinuousOn (Function.uncurry (dftrClassicalWt l Dax v k n Cbar w))
      (Set.Icc 0 l ×ˢ Set.Ioo 0 T) := hwt_cont
  let δ : ℝ := min (t / 2) ((T - t) / 2)
  have hδpos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  let t₁ : ℝ := t - δ
  let t₂ : ℝ := t + δ
  have hδ_le1 : δ ≤ t / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (T - t) / 2 := min_le_right _ _
  have ht₁₂_sub : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 T := fun s hs ↦
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hw_sub : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂) :=
    hw_cont.mono (prod_mono_right ht₁₂_sub)
  have hwt_sub : ContinuousOn (Function.uncurry (dftrClassicalWt l Dax v k n Cbar w))
      (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂) :=
    hwt_full.mono (prod_mono_right ht₁₂_sub)
  let wρ : ℝ → ℝ → ℝ := fun x s ↦ Real.sqrt (dftrWeight ρ₀ γ x) * w x s
  let wρt : ℝ → ℝ → ℝ := fun x s ↦
    Real.sqrt (dftrWeight ρ₀ γ x) * dftrClassicalWt l Dax v k n Cbar w x s
  have hsq_cont : Continuous (fun x : ℝ ↦ Real.sqrt (dftrWeight ρ₀ γ x)) :=
    Real.continuous_sqrt.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hwρ_cont : ContinuousOn (Function.uncurry wρ) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂) :=
    (hsq_cont.comp continuous_fst).continuousOn.mul hw_sub
  have hwρt_cont : ContinuousOn (Function.uncurry wρt) (Set.Icc 0 l ×ˢ Set.Icc t₁ t₂) :=
    (hsq_cont.comp continuous_fst).continuousOn.mul hwt_sub
  have hwρ_deriv : ∀ x ∈ Set.Icc 0 l, ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ ↦ wρ x τ) (wρt x s) s := fun x hx s hs ↦ by
    let δ' : ℝ := min (t / 4) ((T - t) / 4)
    have hδ'pos : 0 < δ' := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have hδ'_le1 : δ' ≤ t / 4 := min_le_left _ _
    have hδ'_le2 : δ' ≤ (T - t) / 4 := min_le_right _ _
    have ht_open_sub : Set.Icc (t - δ - δ') (t + δ + δ') ⊆ Set.Ioo 0 T := fun r hr ↦
      ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩
    have hs_mem : s ∈ Set.Ioo (t - δ - δ') (t + δ + δ') :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hwd := hasDerivAt_extension_to_endpoints hl
      (hw_cont.mono (prod_mono_right ht_open_sub))
      (hwt_full.mono (prod_mono_right ht_open_sub))
      (fun y hy r hr ↦ by
        have hr' := ht_open_sub (Ioo_subset_Icc_self hr)
        rw [dftrClassicalWt_eq_interior hl (hw'.1 r hr') hy]
        exact hw'.2.1 y hy r hr') hx hs_mem
    exact hwd.const_mul (Real.sqrt (dftrWeight ρ₀ γ x))
  have hE_eq : ∀ s : ℝ, dftrEnergy l ρ₀ γ w s = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..l, wρ x s ^ 2 := by
    intro s
    rw [dftrEnergy_def]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [wρ]
    rw [mul_pow, Real.sq_sqrt (dftrWeight_nonneg hρ₀.le γ x)]
  have h_leibniz := intervalIntegral.hasDerivAt_half_integral_sq (w := wρ) (wt := wρt)
    (s := fun _ ↦ l) hδpos hwρ_cont hwρt_cont hwρ_deriv (left_mem_Icc.mpr hl.le)
    (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hl.le) (hasDerivAt_const t l)
  simp only [mul_zero, zero_add] at h_leibniz
  have h_deriv : HasDerivAt (dftrEnergy l ρ₀ γ w) (∫ x in (0 : ℝ)..l, wρ x t * wρt x t) t := by
    have h1 := h_leibniz.congr_of_eventuallyEq (Eventually.of_forall hE_eq)
    simpa only [dftrEnergy_def] using h1
  refine ⟨∫ x in (0 : ℝ)..l, wρ x t * wρt x t, h_deriv, ?_⟩
  have h_pt : (∫ x in (0 : ℝ)..l, wρ x t * wρt x t) =
      ∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
        (w x t * dftrClassicalWt l Dax v k n Cbar w x t) := by
    rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [wρ, wρt]
    rw [show Real.sqrt (dftrWeight ρ₀ γ x) * w x t *
          (Real.sqrt (dftrWeight ρ₀ γ x) * dftrClassicalWt l Dax v k n Cbar w x t) =
        (Real.sqrt (dftrWeight ρ₀ γ x) * Real.sqrt (dftrWeight ρ₀ γ x)) *
          (w x t * dftrClassicalWt l Dax v k n Cbar w x t) by ring,
      Real.mul_self_sqrt (dftrWeight_nonneg hρ₀.le γ x)]
  obtain ⟨ξ, hξ, hval, hgrad, hhess, -⟩ :=
    exists_mem_dftrH2Submodule_of_contDiffOn hl (hw'.1 t ht) (hw.feedback_robin_bc ht)
      (hw'.2.2 t ht).2
  have h_split :
      (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
          (w x t * dftrClassicalWt l Dax v k n Cbar w x t)) =
        (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
            ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
              v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x) *
              TauCeti.Wkp.value 2 ξ x)) +
          ∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
            (w x t * (k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n)) := by
    have h_int_lin : IntegrableOn (fun x ↦ dftrWeight ρ₀ γ x *
          ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
            v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x) *
            TauCeti.Wkp.value 2 ξ x)) (Set.Ioo 0 l) volume := by
      have h1 : MemLp (fun x ↦ dftrWeight ρ₀ γ x * TauCeti.Wkp.value 2 ξ x) 2
          (volume.restrict (Set.Ioo 0 l)) := by
        have hcont : ContinuousOn (fun x ↦ dftrWeight ρ₀ γ x * w x t) (Set.Icc 0 l) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn).mul
            (hw'.1 t ht).continuousOn
        refine (ContinuousOn.memLp_restrict_of_subset_isCompact hcont isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2).ae_eq ?_
        filter_upwards [hval] with x hx
        rw [hx]
      have h2 : MemLp (fun x ↦ Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
            v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x) 2
          (volume.restrict (Set.Ioo 0 l)) := by
        simpa only [coe_dftrOpen] using (Lp.memLp (dftrDifferentialL l Dax v ξ)).ae_eq
          (dftrDifferentialL_ae_eq l Dax v ξ)
      refine (h1.integrable_mul h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      ring
    have h_int_full : IntegrableOn
        (fun x ↦ dftrWeight ρ₀ γ x * (w x t * dftrClassicalWt l Dax v k n Cbar w x t))
        (Set.Ioo 0 l) volume := by
      have hρ_cont : ContinuousOn (dftrWeight ρ₀ γ) (Set.Icc 0 l) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hwt_slice :
          ContinuousOn (fun x ↦ dftrClassicalWt l Dax v k n Cbar w x t) (Set.Icc 0 l) :=
        continuousOn_slice_left hwt_full ht
      exact ((hρ_cont.mul ((hw'.1 t ht).continuousOn.mul hwt_slice)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have h_reac_ae :
        (fun x ↦ dftrWeight ρ₀ γ x * (w x t * dftrClassicalWt l Dax v k n Cbar w x t) -
          dftrWeight ρ₀ γ x * ((Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
            v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x) *
            TauCeti.Wkp.value 2 ξ x)) =ᵐ[volume.restrict (Set.Ioo 0 l)]
          fun x ↦ dftrWeight ρ₀ γ x * (w x t * (k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n)) := by
      filter_upwards [hval, hgrad, hhess, ae_restrict_mem measurableSet_Ioo]
        with x hxval hxgrad hxhess hxI
      rw [hxval, hxgrad, hxhess, dftrClassicalWt_eq_interior hl (hw'.1 t ht) hxI]
      ring
    have h_int_reac : IntegrableOn
        (fun x ↦ dftrWeight ρ₀ γ x * (w x t * (k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n)))
        (Set.Ioo 0 l) volume :=
      (h_int_full.sub h_int_lin).congr h_reac_ae
    rw [← integral_add h_int_lin h_int_reac]
    refine integral_congr_ae ?_
    filter_upwards [hval, hgrad, hhess, ae_restrict_mem measurableSet_Ioo]
      with x hxval hxgrad hxhess hxI
    rw [hxval, hxgrad, hxhess, dftrClassicalWt_eq_interior hl (hw'.1 t ht) hxI]
    ring
  have h_reac_nonpos : (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x *
      (w x t * (k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n))) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
    have hx := Ioo_subset_Icc_self hxI
    have h1 : 0 ≤ Cbar x := hC_nn x hx
    have h2 : 0 ≤ w x t + Cbar x := hsum_nn x hx
    have hprod : 0 ≤ ((w x t + Cbar x) - Cbar x) * ((w x t + Cbar x) ^ n - (Cbar x) ^ n) := by
      rcases le_total (Cbar x) (w x t + Cbar x) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.rpow_le_rpow h1 hle hn))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.rpow_le_rpow h2 hle hn))
    have hpt : dftrWeight ρ₀ γ x * (w x t * (k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n)) =
        -(dftrWeight ρ₀ γ x * k * (((w x t + Cbar x) - Cbar x) *
          ((w x t + Cbar x) ^ n - (Cbar x) ^ n))) := by ring
    rw [hpt]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (dftrWeight_nonneg hρ₀.le γ x) hk) hprod)
  have h_lin_le := dftrWeightedH2_inner_le hl hDax hv hα hρ₀ hγ0 hγ1 hξ
  have h_en_eq : (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x * (TauCeti.Wkp.value 2 ξ x) ^ 2) =
      2 * dftrEnergy l ρ₀ γ w t := by
    rw [dftrEnergy_def, intervalIntegral.integral_of_le hl.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have heq : (∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x * (TauCeti.Wkp.value 2 ξ x) ^ 2) =
        ∫ x in Set.Ioo 0 l, dftrWeight ρ₀ γ x * w x t ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hval] with x hx
      rw [hx]
    rw [heq]
    ring
  rw [h_en_eq] at h_lin_le
  rw [h_pt, h_split]
  linarith

/-- **Classical energy decay `Eq. (4.6)` (`Theorem 4.3`)**: with `γ = v / (2 D_ax)` and
`ρ₀ > 0`, any nonnegative classical solution `w` of `Eq. (3.3)`–`Eq. (3.4)` satisfies
`ℰ(t) ≤ exp(-(v² / (4 D_ax)) t) ℰ(0) ≤ exp(-(v² / (8 D_ax)) t) ℰ(0)` for all `t ∈ [0, T]`. -/
theorem dftrClassicalSol_energy_le {l Dax v k n T α ρ₀ : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hρ₀ : 0 < ρ₀) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x)
    {w : ℝ → ℝ → ℝ} (hw : IsDFTRClassicalSol l Dax v k n T Cbar w (dftrFeedbackControl α w))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc 0 T))
    (hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        Dax * iteratedDerivWithin 2 (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 -
          v * derivWithin (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 + k * (Cbar p.1) ^ n -
          k * (w p.1 p.2 + Cbar p.1) ^ n)
      (Set.Icc 0 l ×ˢ Set.Ioo 0 T))
    (hsum_nn : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x) :
    let γ : ℝ := v / (2 * Dax)
    ∀ t ∈ Set.Icc 0 T,
      dftrEnergy l ρ₀ γ w t ≤ Real.exp (-(v ^ 2 / (4 * Dax)) * t) * dftrEnergy l ρ₀ γ w 0 ∧
        dftrEnergy l ρ₀ γ w t ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * dftrEnergy l ρ₀ γ w 0 := by
  classical
  intro γ t ht
  rcases hT.eq_or_lt with rfl | _
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [ht0]
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : Dax * γ ≤ v := by
    dsimp only [γ]
    rw [show Dax * (v / (2 * Dax)) = v / 2 by field_simp]
    linarith
  have hrate : γ * (v - Dax * γ) = v ^ 2 / (4 * Dax) := by
    dsimp only [γ]
    field_simp
    ring
  let lam : ℝ := v ^ 2 / (4 * Dax)
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * dftrEnergy l ρ₀ γ w s
  have hE_cont : ContinuousOn (dftrEnergy l ρ₀ γ w) (Set.Icc 0 T) := by
    have hF_cont : ContinuousOn (Function.uncurry fun x s ↦ dftrWeight ρ₀ γ x * w x s ^ 2)
        (Set.Icc 0 l ×ˢ Set.Icc 0 T) := by
      have hρ : Continuous (fun p : ℝ × ℝ ↦ dftrWeight ρ₀ γ p.1) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
      exact hρ.continuousOn.mul (hw_cont.pow 2)
    have hint_cont := intervalIntegral.continuousOn_integral_upper_of_continuousOn hF_cont
      (left_mem_Icc.mpr hl.le) continuousOn_const fun _ _ ↦ right_mem_Icc.mpr hl.le
    change ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..l, dftrWeight ρ₀ γ x * w x t ^ 2)
      (Set.Icc 0 T)
    exact continuousOn_const.mul hint_cont
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
  have hex : ∀ s ∈ Set.Ioo 0 T, ∃ E' : ℝ, HasDerivAt (dftrEnergy l ρ₀ γ w) E' s ∧
      E' ≤ -lam * dftrEnergy l ρ₀ γ w s := fun s hs ↦ by
    have h := dftrClassicalSol_energy_hasDerivAt_le hl hDax.le hv hα hk hn hρ₀ hγ0 hγ1 hC_nn hw
      (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)) hwt_cont hs (hsum_nn s hs)
    rwa [hrate] at h
  let E'fun : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ioo 0 T then (hex s hs).choose else 0
  let g' : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (lam * dftrEnergy l ρ₀ γ w s + E'fun s)
  have hg_deriv : ∀ s ∈ interior (Set.Icc 0 T),
      HasDerivWithinAt g (g' s) (interior (Set.Icc 0 T)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hsp := (hex s hs).choose_spec
    have hE' : HasDerivAt (dftrEnergy l ρ₀ γ w) (E'fun s) s := by
      dsimp only [E'fun]
      rw [dite_eq_left hs]
      exact hsp.1
    have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (Real.exp (lam * s) * lam) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam s := by
        simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' s).const_mul lam
      exact (Real.hasDerivAt_exp (lam * s)).comp s h1
    have hmul := hexp.mul hE'
    exact hmul.congr_deriv (by dsimp only [g']; ring) |>.hasDerivWithinAt
  have hg_nonpos : ∀ s ∈ interior (Set.Icc 0 T), g' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hsp := (hex s hs).choose_spec
    have hE'_le : E'fun s ≤ -lam * dftrEnergy l ρ₀ γ w s := by
      dsimp only [E'fun]
      rw [dite_eq_left hs]
      exact hsp.2
    dsimp only [g']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hanti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv hg_nonpos
  have hg_le : g t ≤ g 0 := hanti (left_mem_Icc.mpr hT) ht ht.1
  have hg0 : g 0 = dftrEnergy l ρ₀ γ w 0 := by
    simp only [g, mul_zero, Real.exp_zero, one_mul]
  rw [hg0] at hg_le
  have h1 : dftrEnergy l ρ₀ γ w t ≤ Real.exp (-lam * t) * dftrEnergy l ρ₀ γ w 0 := by
    calc dftrEnergy l ρ₀ γ w t
        = Real.exp (-lam * t) * g t := by
          dsimp only [g]
          rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-lam * t) * dftrEnergy l ρ₀ γ w 0 :=
          mul_le_mul_of_nonneg_left hg_le (Real.exp_nonneg _)
  have h2 :
      dftrEnergy l ρ₀ γ w t ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * dftrEnergy l ρ₀ γ w 0 := by
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (dftrEnergy_nonneg hl.le hρ₀.le w 0))
    have hlam8 : v ^ 2 / (8 * Dax) ≤ lam := by
      dsimp only [lam]
      have h4 : 0 < 4 * Dax := by positivity
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [inv_pos.mpr h4, mul_inv_cancel₀ h4.ne',
        show (8 * Dax)⁻¹ = (1 / 2 : ℝ) * (4 * Dax)⁻¹ by field_simp; ring]
    nlinarith [ht.1]
  exact ⟨h1, h2⟩

/-- **Weighted `L²_ρ` decay rate `Eq. (4.7)` and `Eq. (4.8)` for classical
solutions (`Theorem 4.3`)**: for `γ = v / (2 D_ax)` and `ρ₀ > 0`, any classical solution `w`
whose `t = 0` and `t` spatial slices match `u₀, ut ∈ dftrL2 l` almost everywhere satisfies
`‖e ut‖_{L²_ρ} ≤ exp(-(v² / (16 D_ax)) t) ‖e u₀‖_{L²_ρ} = exp(-λ_T t) ‖e u₀‖_{L²_ρ}`. -/
theorem dftrClassicalSol_weighted_norm_le {l Dax v k n T α ρ₀ : ℝ}
    (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hρ₀ : 0 < ρ₀) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x)
    {w : ℝ → ℝ → ℝ} (hw : IsDFTRClassicalSol l Dax v k n T Cbar w (dftrFeedbackControl α w))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc 0 T))
    (hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        Dax * iteratedDerivWithin 2 (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 -
          v * derivWithin (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 + k * (Cbar p.1) ^ n -
          k * (w p.1 p.2 + Cbar p.1) ^ n)
      (Set.Icc 0 l ×ˢ Set.Ioo 0 T))
    (hsum_nn : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x)
    {u₀ : dftrL2 l} (hu₀ : (u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] fun x ↦ w x 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ut : dftrL2 l}
    (hut : (ut : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] fun x ↦ w x t) :
    let γ : ℝ := v / (2 * Dax)
    let e := dftrL2EquivWeighted hl.le hρ₀ γ
    ‖e ut‖ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖e u₀‖ ∧
      ‖e ut‖ ≤ Real.exp (-(dftrTheoreticalDecayRate v Dax) * t) * ‖e u₀‖ := by
  intro γ e
  have hdec := dftrClassicalSol_energy_le hl hDax hv hα hk hn hρ₀ hT hC_nn hw hw_cont hwt_cont
    hsum_nn t ht
  have hEt : dftrEnergy l ρ₀ γ w t = (1 / 2 : ℝ) * ‖e ut‖ ^ 2 :=
    dftrEnergy_eq_half_norm_sq hl hρ₀ hut
  have hE0 : dftrEnergy l ρ₀ γ w 0 = (1 / 2 : ℝ) * ‖e u₀‖ ^ 2 :=
    dftrEnergy_eq_half_norm_sq hl hρ₀ hu₀
  have hsq_sharp : ‖e ut‖ ^ 2 ≤ (Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖e u₀‖) ^ 2 := by
    have h1 := hdec.1
    rw [hEt, hE0] at h1
    have hmul : ‖e ut‖ ^ 2 ≤ Real.exp (-(v ^ 2 / (4 * Dax)) * t) * ‖e u₀‖ ^ 2 := by linarith
    have hexp : Real.exp (-(v ^ 2 / (4 * Dax)) * t) =
        (Real.exp (-(v ^ 2 / (8 * Dax)) * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [mul_pow, ← hexp]
  have hsharp : ‖e ut‖ ≤ Real.exp (-(v ^ 2 / (8 * Dax)) * t) * ‖e u₀‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hsq_sharp
  refine ⟨hsharp, hsharp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (norm_nonneg _))⟩
  rw [dftrTheoreticalDecayRate_def]
  have h8 : 0 < 8 * Dax := by positivity
  have hle : v ^ 2 / (16 * Dax) ≤ v ^ 2 / (8 * Dax) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [inv_pos.mpr h8, mul_inv_cancel₀ h8.ne',
      show (16 * Dax)⁻¹ = (1 / 2 : ℝ) * (8 * Dax)⁻¹ by field_simp; ring]
  nlinarith [ht.1]

end Papers.arxiv_2411_11550

end
