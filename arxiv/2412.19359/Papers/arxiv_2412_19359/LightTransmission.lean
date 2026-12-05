module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19359.Defs
public import Papers.arxiv_2412_19359.Asymptotics
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Papers.arxiv_2412_19359.MeasureAndMarkov
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transmission of Light Through Porous Media

Section 3 of B. C. Kiedrowski and E. H. Vu, *Transit-Length Distribution for Particle Transport
in Binary Markovian Mixed Media*, `arXiv:2412.19359v1` (2024), under standard Lean axioms:
porosity, 1-D slab Boltzmann ODE (`slabAttenCoeff`, `realizationAngularFlux`), ensemble flux and
partial current (`porousAngularFlux`, `porousPartialCurrent`, `partialCurrent_dirac_one`),
atomic-mix limits, Taylor expansion (`attenTaylorA1`, `attenTaylorA2`), erf-based flux
(`porousFluxAntideriv`, `porousAsympAngularFlux`), and errata witnesses.
-/

public section
noncomputable section

open MeasureTheory Set Real Filter Topology BoundedContinuousFunction intervalIntegral
open TauCeti.Real (erf hasDerivAt_erf tendsto_erf_atTop tendsto_erf_atBot)
open scoped ENNReal

namespace Papers.arxiv_2412_19359

/-! ### Equilibrium volume fraction and porosity -/

/-- Porosity `1 - ω` expressed in terms of transition rates `α` and `β`. -/
theorem one_sub_equilibriumVolumeFrac {α β : ℝ} (hαβ : α + β ≠ 0) :
    1 - equilibriumVolumeFrac α β = α / (α + β) := by
  rw [equilibriumVolumeFrac_def]; field_simp [hαβ]; ring

/-- Porosity `1 - ω` in terms of mean chord lengths `Λ_A` and `Λ_B`. -/
theorem one_sub_equilibriumVolumeFrac_rateFromMeanChord {Λ_A Λ_B : ℝ}
    (hA : 0 < Λ_A) (hB : 0 < Λ_B) :
    1 - equilibriumVolumeFrac (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B) =
      Λ_B / (Λ_A + Λ_B) := by
  rw [equilibriumVolumeFrac_rateFromMeanChord hA hB]; field_simp [(add_pos hA hB).ne']; ring

/-- Porosity `1 - ω` in terms of the rate ratio `k = β / α`. -/
theorem one_sub_equilibriumVolumeFrac_eq_ratio {α k : ℝ} (hα : α ≠ 0) (hk : 1 + k ≠ 0) :
    1 - equilibriumVolumeFrac α (k * α) = 1 / (1 + k) := by
  rw [equilibriumVolumeFrac_eq_ratio hα]; field_simp [hk]; ring

/-- Rate ratio `k = β / α` in terms of mean chord lengths `Λ_A` and `Λ_B`. -/
theorem rateRatio_rateFromMeanChord {Λ_A Λ_B : ℝ} (hA : 0 < Λ_A) (hB : 0 < Λ_B) :
    rateRatio (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B) = Λ_A / Λ_B := by
  rw [rateRatio_def, rateFromMeanChord_def, rateFromMeanChord_def]; field_simp [hA.ne', hB.ne']

/-- Equilibrium volume fraction expressed via both mean chord lengths and rate ratio. -/
theorem equilibriumVolumeFrac_rateFromMeanChord_eq_ratio {Λ_A Λ_B : ℝ}
    (hA : 0 < Λ_A) (hB : 0 < Λ_B) :
    equilibriumVolumeFrac (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B) =
      rateRatio (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B) /
        (1 + rateRatio (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B)) := by
  rw [equilibriumVolumeFrac_rateFromMeanChord hA hB, rateRatio_rateFromMeanChord hA hB]
  field_simp [hB.ne', (add_pos hA hB).ne']; ring

/-! ### 1-D slab linear Boltzmann equation without scattering -/

/-- Random attenuation coefficient `Σ_t(x)`, equal to `σt` in material `A_set` and `0` in void. -/
def slabAttenCoeff (A_set : Set ℝ) (σt x : ℝ) : ℝ := Set.indicator A_set (fun _ ↦ σt) x

/-- Defining formula for `slabAttenCoeff`. -/
theorem slabAttenCoeff_def (A_set : Set ℝ) (σt x : ℝ) :
    slabAttenCoeff A_set σt x = Set.indicator A_set (fun _ ↦ σt) x := (rfl)

/-- Value of `slabAttenCoeff` inside material `A_set`. -/
@[simp] theorem slabAttenCoeff_of_mem {A_set : Set ℝ} {σt x : ℝ} (hx : x ∈ A_set) :
    slabAttenCoeff A_set σt x = σt := Set.indicator_of_mem hx _

/-- Value of `slabAttenCoeff` outside material `A_set`. -/
@[simp] theorem slabAttenCoeff_of_notMem {A_set : Set ℝ} {σt x : ℝ} (hx : x ∉ A_set) :
    slabAttenCoeff A_set σt x = 0 := Set.indicator_of_notMem hx _

/-- Representation of `slabAttenCoeff` as a constant multiple of the indicator of `A_set`. -/
theorem slabAttenCoeff_eq_mul_indicator (A_set : Set ℝ) (σt x : ℝ) :
    slabAttenCoeff A_set σt x = σt * Set.indicator A_set 1 x := by
  by_cases hx : x ∈ A_set <;> simp [hx]

/-- Realization-conditional angular flux along direction cosine `μ > 0` for incident flux `g`. -/
def realizationAngularFlux (g : ℝ → ℝ) (A_set : Set ℝ) (σt x μ : ℝ) : ℝ :=
  g μ * Real.exp (-(1 / μ) * ∫ x' in (0 : ℝ)..x, slabAttenCoeff A_set σt x')

/-- Defining formula for `realizationAngularFlux`. -/
theorem realizationAngularFlux_def (g : ℝ → ℝ) (A_set : Set ℝ) (σt x μ : ℝ) :
    realizationAngularFlux g A_set σt x μ =
      g μ * Real.exp (-(1 / μ) * ∫ x' in (0 : ℝ)..x, slabAttenCoeff A_set σt x') := (rfl)

/-- Boundary condition at `x = 0` for the realization-conditional angular flux. -/
@[simp] theorem realizationAngularFlux_zero (g : ℝ → ℝ) (A_set : Set ℝ) (σt μ : ℝ) :
    realizationAngularFlux g A_set σt 0 μ = g μ := by simp [realizationAngularFlux_def]

/-- Transit-length representation of `realizationAngularFlux` along a ray of length `x / μ`. -/
theorem realizationAngularFlux_eq_exp_neg_mul (g : ℝ → ℝ) (A_set : Set ℝ) (σt x μ : ℝ) :
    realizationAngularFlux g A_set σt x μ =
      g μ * Real.exp (-σt * ((1 / μ) * ∫ x' in (0 : ℝ)..x, Set.indicator A_set 1 x')) := by
  rw [realizationAngularFlux_def, show (fun x' ↦ slabAttenCoeff A_set σt x') =
      fun x' ↦ σt * Set.indicator A_set 1 x' from
    funext (slabAttenCoeff_eq_mul_indicator A_set σt), intervalIntegral.integral_const_mul]
  congr 2; ring

/-- Volume representation of the realization angular flux for measurable `A_set` and `0 ≤ x`. -/
theorem realizationAngularFlux_eq_exp_neg_volume (g : ℝ → ℝ) {A_set : Set ℝ}
    (hA : MeasurableSet A_set) (σt : ℝ) {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) :
    realizationAngularFlux g A_set σt x μ =
      g μ * Real.exp (-σt * (volume.real (A_set ∩ Ioc 0 x) / μ)) := by
  rw [realizationAngularFlux_eq_exp_neg_mul, intervalIntegral.integral_of_le hx,
    MeasureTheory.setIntegral_indicator hA]
  simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  congr 2; ring

private lemma stronglyMeasurable_slabAttenCoeff {A_set : Set ℝ} (hA : MeasurableSet A_set)
    (σt : ℝ) : StronglyMeasurable (slabAttenCoeff A_set σt) :=
  (funext (slabAttenCoeff_def A_set σt)) ▸ stronglyMeasurable_const.indicator hA

/-- Interval integrability of `slabAttenCoeff` for any measurable material set. -/
theorem intervalIntegrable_slabAttenCoeff {A_set : Set ℝ} (hA : MeasurableSet A_set)
    (σt a b : ℝ) : IntervalIntegrable (slabAttenCoeff A_set σt) volume a b :=
  intervalIntegrable_iff.mpr <| IntegrableOn.of_bound measure_Ioc_lt_top
    (stronglyMeasurable_slabAttenCoeff hA σt).aestronglyMeasurable |σt|
    (ae_of_all _ fun y ↦ by by_cases hy : y ∈ A_set <;> simp [hy])

/-- Continuity of `slabAttenCoeff` on the interior of `A_set`. -/
theorem continuousAt_slabAttenCoeff_of_mem_interior {A_set : Set ℝ} {σt x : ℝ}
    (hx : x ∈ interior A_set) : ContinuousAt (slabAttenCoeff A_set σt) x :=
  (continuousAt_const (y := σt)).congr <| Filter.Eventually.mono
    (mem_interior_iff_mem_nhds.mp hx) fun _ hy ↦ (slabAttenCoeff_of_mem hy).symm

/-- Continuity of `slabAttenCoeff` on the interior of the void set `A_setᶜ`. -/
theorem continuousAt_slabAttenCoeff_of_mem_interior_compl {A_set : Set ℝ} {σt x : ℝ}
    (hx : x ∈ interior A_setᶜ) : ContinuousAt (slabAttenCoeff A_set σt) x :=
  (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
    (mem_interior_iff_mem_nhds.mp hx) fun _ hy ↦ (slabAttenCoeff_of_notMem hy).symm

/-- Spatial derivative of `realizationAngularFlux` at continuity points of `slabAttenCoeff`. -/
theorem hasDerivAt_realizationAngularFlux {g : ℝ → ℝ} {A_set : Set ℝ} (hA : MeasurableSet A_set)
    {σt x μ : ℝ} (hcont : ContinuousAt (slabAttenCoeff A_set σt) x) :
    HasDerivAt (fun x' ↦ realizationAngularFlux g A_set σt x' μ)
      (-(slabAttenCoeff A_set σt x / μ) * realizationAngularFlux g A_set σt x μ) x := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_slabAttenCoeff hA σt 0 x)
    (stronglyMeasurable_slabAttenCoeff hA σt).stronglyMeasurableAtFilter hcont
  refine (((hint.const_mul (-(1 / μ))).exp).const_mul (g μ)).congr_deriv
    (by rw [realizationAngularFlux_def]; ring)

/-- The realization angular flux satisfies the 1-D slab Boltzmann ODE without scattering. -/
theorem boltzmann_ode_realizationAngularFlux {g : ℝ → ℝ} {A_set : Set ℝ}
    (hA : MeasurableSet A_set) {σt x μ : ℝ} (hcont : ContinuousAt (slabAttenCoeff A_set σt) x)
    (hμ : μ ≠ 0) :
    μ * deriv (fun x' ↦ realizationAngularFlux g A_set σt x' μ) x +
      slabAttenCoeff A_set σt x * realizationAngularFlux g A_set σt x μ = 0 := by
  rw [(hasDerivAt_realizationAngularFlux hA hcont).deriv]; field_simp [hμ]; ring

/-! ### Exact ensemble-averaged angular flux, partial current, and atomic-mix limit -/

/-- Exact ensemble-averaged angular flux through the binary Markovian porous medium. -/
def porousAngularFlux (α β ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  g μ * ∫ ℓ, Real.exp (-σt * ℓ) ∂(transitMeasureA α β ω (x / μ))

/-- Defining formula for `porousAngularFlux`. -/
theorem porousAngularFlux_def (α β ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) :
    porousAngularFlux α β ω σt g x μ =
      g μ * ∫ ℓ, Real.exp (-σt * ℓ) ∂(transitMeasureA α β ω (x / μ)) := (rfl)

private lemma integrableOn_mul_exp_of_Ioo {d : ℝ → ℝ} {s : ℝ} (σt : ℝ)
    (hd_meas : Measurable d) (hd_nn : ∀ ℓ, 0 ≤ d ℓ) (hd_int : IntegrableOn d (Ioo 0 s)) :
    IntegrableOn (fun ℓ ↦ d ℓ * Real.exp (-σt * ℓ)) (Ioo 0 s) := by
  refine (hd_int.const_mul (Real.exp (|σt| * s))).mono'
    ((hd_meas.mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ hℓ
  have hbd : -σt * ℓ ≤ |σt| * s := (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left ((abs_of_nonneg hℓ.1.le).symm ▸ hℓ.2.le) (abs_nonneg σt)
  rw [Real.norm_of_nonneg (mul_nonneg (hd_nn ℓ) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbd) (hd_nn ℓ)).trans_eq (mul_comm _ _)

private lemma integral_exp_dirac_add_withDensity {r p s σt : ℝ} {d : ℝ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ ℓ, 0 ≤ d ℓ) (hd_supp : ∀ ℓ ∉ Ioo 0 s, d ℓ = 0)
    (hd_int : IntegrableOn d (Ioo 0 s)) :
    Integrable (fun ℓ ↦ Real.exp (-σt * ℓ))
        (ENNReal.ofReal r • Measure.dirac p + volume.withDensity fun ℓ ↦ ENNReal.ofReal (d ℓ)) ∧
      ∫ ℓ, Real.exp (-σt * ℓ) ∂(ENNReal.ofReal r • Measure.dirac p +
          volume.withDensity fun ℓ ↦ ENNReal.ofReal (d ℓ)) =
        ENNReal.toReal (ENNReal.ofReal r) * Real.exp (-σt * p) +
          ∫ ℓ in Ioo 0 s, d ℓ * Real.exp (-σt * ℓ) := by
  have hprod : Integrable (fun ℓ ↦ d ℓ * Real.exp (-σt * ℓ)) :=
    (integrableOn_mul_exp_of_Ioo σt hd_meas hd_nn hd_int).integrable_of_forall_notMem_eq_zero
      fun ℓ hℓ ↦ by simp [hd_supp ℓ hℓ]
  have hint_wd : Integrable (fun ℓ ↦ Real.exp (-σt * ℓ))
      (volume.withDensity fun ℓ ↦ ENNReal.ofReal (d ℓ)) :=
    (integrable_withDensity_iff_integrable_smul hd_meas.real_toNNReal).mpr <| hprod.congr <|
      ae_of_all _ fun ℓ ↦ by simp [NNReal.smul_def, Real.coe_toNNReal (d ℓ) (hd_nn ℓ)]
  have hint_dir : Integrable (fun ℓ ↦ Real.exp (-σt * ℓ))
      (ENNReal.ofReal r • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_dir.add_measure hint_wd, ?_⟩
  rw [integral_add_measure hint_dir hint_wd, MeasureTheory.integral_smul_measure, integral_dirac,
    smul_eq_mul, show (fun ℓ ↦ ENNReal.ofReal (d ℓ)) = fun ℓ ↦ ((d ℓ).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hd_meas.real_toNNReal,
    show (fun ℓ ↦ (d ℓ).toNNReal • Real.exp (-σt * ℓ)) = fun ℓ ↦ d ℓ * Real.exp (-σt * ℓ) from
      funext fun ℓ ↦ by simp [NNReal.smul_def, Real.coe_toNNReal (d ℓ) (hd_nn ℓ)],
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro ℓ hℓ; simp [hd_supp ℓ hℓ]

/-- Decomposition of the exact ensemble-averaged angular flux into uncollided and continuous
parts. -/
theorem porousAngularFlux_eq {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (σt : ℝ) (g : ℝ → ℝ) {x μ : ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) :
    porousAngularFlux α β ω σt g x μ =
      g μ * (ω * Real.exp (-(α + σt) * (x / μ)) + (1 - ω) * Real.exp (-β * (x / μ)) +
        ∫ ℓ in Ioo 0 (x / μ), transitDensityA α β ω ℓ (x / μ) * Real.exp (-σt * ℓ)) := by
  set s := x / μ; have hs : 0 ≤ s := div_nonneg hx hμ.le
  have hIAA := integrableOn_transitDensityAA hα hβ hs
  have hIAB := integrableOn_transitDensityAB hα hβ hs
  obtain ⟨hmAA, hI_AA0⟩ := integral_exp_dirac_add_withDensity (p := s) (r := Real.exp (-α * s))
    (σt := σt) (measurable_transitDensityAA α β s) (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s)
    (fun _ hℓ ↦ transitDensityAA_of_notMem hℓ) hIAA
  obtain ⟨hmAB, hI_AB0⟩ := integral_exp_dirac_add_withDensity (p := 0) (r := Real.exp (-β * s))
    (σt := σt) (measurable_transitDensityAB α β s) (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s)
    (fun _ hℓ ↦ transitDensityAB_of_notMem hℓ) hIAB
  rw [← transitMeasureAA_def] at hmAA hI_AA0; rw [← transitMeasureAB_def] at hmAB hI_AB0
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add,
    show -α * s + -σt * s = -(α + σt) * s by ring] at hI_AA0
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_zero, Real.exp_zero, mul_one] at hI_AB0
  have h1 := integrableOn_mul_exp_of_Ioo σt (measurable_transitDensityAA α β s)
    (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s) hIAA
  have h2 := integrableOn_mul_exp_of_Ioo σt (measurable_transitDensityAB α β s)
    (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s) hIAB
  have hcongr : ∫ ℓ in Ioo 0 s, transitDensityA α β ω ℓ s * Real.exp (-σt * ℓ) =
      (ω * ∫ ℓ in Ioo 0 s, transitDensityAA α β ℓ s * Real.exp (-σt * ℓ)) +
      (1 - ω) * ∫ ℓ in Ioo 0 s, transitDensityAB α β ℓ s * Real.exp (-σt * ℓ) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (h1.const_mul ω) (h2.const_mul (1 - ω))]
    exact setIntegral_congr_fun measurableSet_Ioo fun ℓ _ ↦ by rw [transitDensityA_def]; ring
  rw [porousAngularFlux_def, transitMeasureA_def,
    integral_add_measure (hmAA.smul_measure ENNReal.ofReal_ne_top)
      (hmAB.smul_measure ENNReal.ofReal_ne_top), MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hω0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hω1), smul_eq_mul, smul_eq_mul, hI_AA0, hI_AB0,
    hcongr]; ring

/-- Rightward partial current `J^+(X) = ∫_0^1 μ ψ(X, μ) dμ` at depth `X`. -/
def porousPartialCurrent (X : ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, μ * ψ X μ

/-- Defining formula for `porousPartialCurrent`. -/
theorem porousPartialCurrent_def (X : ℝ) (ψ : ℝ → ℝ → ℝ) :
    porousPartialCurrent X ψ = ∫ μ in (0 : ℝ)..1, μ * ψ X μ := (rfl)

/-- Beam source evaluation with `g₁(μ) = δ(1 - μ)` selects normal incidence `μ = 1`. -/
theorem partialCurrent_dirac_one (X : ℝ) (T : ℝ → ℝ → ℝ) :
    ∫ μ, μ * T X μ ∂(Measure.dirac 1) = T X 1 := by simp [integral_dirac]

/-- Isotropic flux partial current with `g₂(μ) = 2` on `[0, 1]`. -/
theorem porousPartialCurrent_isotropic (X : ℝ) (T : ℝ → ℝ → ℝ) :
    porousPartialCurrent X (fun x μ ↦ 2 * T x μ) = 2 * ∫ μ in (0 : ℝ)..1, μ * T X μ := by
  rw [porousPartialCurrent_def, ← intervalIntegral.integral_const_mul]; congr 1 with μ; ring

/-- Normalization check for the isotropic boundary flux `g₂(μ) = 2` on `[0, 1]`. -/
theorem partialCurrent_isotropic_norm : ∫ μ in (0 : ℝ)..1, μ * (2 : ℝ) = 1 := by
  norm_num [intervalIntegral.integral_mul_const]

/-- Atomic-mix limit of the exact ensemble-averaged angular flux as `α → ∞`. -/
theorem tendsto_porousAngularFlux_atTop {k ω : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (σt : ℝ) (g : ℝ → ℝ) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) :
    Tendsto (fun α ↦ porousAngularFlux α (k * α) ω σt g x μ) atTop
      (𝓝 (g μ * Real.exp (-(k / (1 + k)) * σt * (x / μ)))) := by
  set s := x / μ
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ Eq.symm ?_)
    dsimp only; rw [porousAngularFlux_eq hα (mul_nonneg hk.le hα) hω.1 hω.2 σt g le_rfl hμ]
    simp [s, Real.exp_zero]
  · have hs : 0 < s := div_pos hx_pos hμ
    let P : ℝ → ProbabilityMeasure ℝ := fun α ↦
      if h : 0 < α then transitProbaA α (k * α) ω s h (mul_pos hk h) hs hω.1 hω.2
      else diracProba (k / (1 + k) * s)
    have hbd (w : ℝ) : |Real.exp (-σt * min s (max 0 w))| ≤ Real.exp (|σt| * s) := by
      rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg (le_min hs.le (le_max_left 0 w))]
      exact mul_le_mul_of_nonneg_left (min_le_left s _) (abs_nonneg σt)
    let φ : ℝ →ᵇ ℝ :=
      { toFun := fun ℓ ↦ Real.exp (-σt * min s (max 0 ℓ)), continuous_toFun := by fun_prop
        map_bounded' := ⟨2 * Real.exp (|σt| * s), fun u v ↦
          (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (by linarith [hbd u, hbd v]))⟩ }
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_transitProbaA hk hω hs)) φ
    have hm : k / (1 + k) * s ∈ Icc 0 s :=
      ⟨by positivity, mul_le_of_le_one_left hs.le ((div_le_one (by linarith)).mpr (by linarith))⟩
    have hdir : ∫ ℓ, φ ℓ ∂(diracProba (k / (1 + k) * s) : Measure ℝ) =
        Real.exp (-(k / (1 + k)) * σt * s) := by
      simp only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac, φ,
        BoundedContinuousFunction.coe_mk, max_eq_right hm.1, min_eq_right hm.2]; congr 1; ring
    rw [hdir] at hlim; refine (hlim.const_mul (g μ)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    rw [show (P α : Measure ℝ) = transitMeasureA α (k * α) ω s by
        simp [P, zero_lt_one.trans_le hα],
      porousAngularFlux_def]; congr 1
    have hcomp_null {r p : ℝ} {d : ℝ → ℝ} (hp : p ∈ Icc 0 s) (hd : ∀ ℓ ∉ Ioo 0 s, d ℓ = 0) :
        (ENNReal.ofReal r • Measure.dirac p +
          volume.withDensity fun ℓ ↦ ENNReal.ofReal (d ℓ)) (Icc 0 s)ᶜ = 0 := by
      rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl,
        indicator_of_notMem (notMem_compl_iff.mpr hp), mul_zero, zero_add,
        withDensity_apply _ measurableSet_Icc.compl, setLIntegral_eq_zero
          measurableSet_Icc.compl fun ℓ hℓ ↦ by simp [hd ℓ (fun h ↦ hℓ (Ioo_subset_Icc_self h))]]
    have hnull : transitMeasureA α (k * α) ω s (Icc 0 s)ᶜ = 0 := by
      rw [transitMeasureA_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        transitMeasureAA_def, transitMeasureAB_def,
        hcomp_null ⟨hs.le, le_rfl⟩ (fun _ ↦ transitDensityAA_of_notMem),
        hcomp_null ⟨le_rfl, hs.le⟩ (fun _ ↦ transitDensityAB_of_notMem), mul_zero, mul_zero,
        add_zero]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ℓ hℓ
    simp [φ, max_eq_right (not_not.mp hℓ).1, min_eq_right (not_not.mp hℓ).2]

/-! ### Second-order Taylor expansion of exponential attenuation -/

/-- First-order Taylor coefficient `a₁ = 2 σt √(k (1 + k) s) / (1 + k)^2` at `u = 0`. -/
def attenTaylorA1 (k σt s : ℝ) : ℝ := 2 * σt * √(k * (1 + k) * s) / (1 + k) ^ 2

/-- Defining formula for `attenTaylorA1`. -/
theorem attenTaylorA1_def (k σt s : ℝ) :
    attenTaylorA1 k σt s = 2 * σt * √(k * (1 + k) * s) / (1 + k) ^ 2 := (rfl)

/-- Second-order Taylor coefficient `a₂ = σt (k^2 + 2 k σt s - 1) / (1 + k)^3` at `u = 0`. -/
def attenTaylorA2 (k σt s : ℝ) : ℝ := σt * (k ^ 2 + 2 * k * σt * s - 1) / (1 + k) ^ 3

/-- Defining formula for `attenTaylorA2`. -/
theorem attenTaylorA2_def (k σt s : ℝ) :
    attenTaylorA2 k σt s = σt * (k ^ 2 + 2 * k * σt * s - 1) / (1 + k) ^ 3 := (rfl)

/-- Value of the exponential attenuation `exp (-σt * ℓ(u))` at `u = 0`. -/
theorem exp_neg_mul_ellFromU_zero {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (σt : ℝ) :
    Real.exp (-σt * ellFromU k 0 s) = Real.exp (-(k / (1 + k)) * σt * s) := by
  rw [ellFromU_zero hk hs]; congr 1; ring

private lemma D_pos_of_mem {k s u : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hu : u ∈ Ioo (-√((1 + k) * s)) (√((1 + k) * s))) : 0 < k * (1 + k) * s - k * u ^ 2 := by
  have hsq : u ^ 2 < (1 + k) * s := by
    simpa [sq_sqrt (by positivity : 0 ≤ (1 + k) * s)] using sq_lt_sq' hu.1 hu.2
  nlinarith

/-- Smoothness (`C^∞`) of `u ↦ exp (-σt * ℓ(u))` on `(-√((1 + k) * s), √((1 + k) * s))`. -/
theorem contDiffAt_exp_neg_mul_ellFromU {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (σt : ℝ)
    (hu : u ∈ Ioo (-√((1 + k) * s)) (√((1 + k) * s))) :
    ContDiffAt ℝ ⊤ (fun v ↦ Real.exp (-σt * ellFromU k v s)) u := by
  have hD_cd : ContDiffAt ℝ ⊤ (fun v ↦ k * (1 + k) * s - k * v ^ 2) u := by fun_prop
  rw [show (fun v ↦ Real.exp (-σt * ellFromU k v s)) =
      fun v ↦ Real.exp (-σt * ((v + √(k * (1 + k) * s - k * v ^ 2)) / (1 + k)) ^ 2) from
    funext fun v ↦ by rw [ellFromU_def]]
  exact (contDiffAt_const.mul
    (((contDiffAt_id.add (hD_cd.sqrt (D_pos_of_mem hk hs hu).ne')).div_const (1 + k)).pow 2)).exp

private lemma hasDerivAt_ellFromU_on_open {k s u : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hu : u ∈ Ioo (-√((1 + k) * s)) (√((1 + k) * s))) :
    let D := fun v ↦ k * (1 + k) * s - k * v ^ 2
    let r := fun v ↦ (v + √(D v)) / (1 + k)
    let r' := fun v ↦ (1 - k * v / √(D v)) / (1 + k)
    HasDerivAt (fun v ↦ ellFromU k v s) (2 * r u * r' u) u := by
  intro D r r'
  have hD_deriv : HasDerivAt D (-2 * k * u) u :=
    ((hasDerivAt_const u _).sub ((hasDerivAt_pow 2 u).const_mul k)).congr_deriv (by simp; ring)
  have hsqrt : HasDerivAt (fun v ↦ √(D v)) (-k * u / √(D u)) u :=
    (hD_deriv.sqrt (D_pos_of_mem hk hs hu).ne').congr_deriv (by ring)
  have hr : HasDerivAt r (r' u) u :=
    (((hasDerivAt_id u).add hsqrt).div_const (1 + k)).congr_deriv (by dsimp [r']; ring)
  rw [show (fun v ↦ ellFromU k v s) = fun v ↦ r v ^ 2 from funext fun v ↦ ellFromU_def k v s]
  exact (hr.pow 2).congr_deriv (by simp)

/-- First derivative of `u ↦ exp (-σt * ℓ(u))` at `u = 0`. -/
theorem hasDerivAt_exp_neg_mul_ellFromU_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (σt : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-σt * ellFromU k u s))
      (-attenTaylorA1 k σt s * Real.exp (-(k / (1 + k)) * σt * s)) 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-√((1 + k) * s)) (√((1 + k) * s)) :=
    ⟨neg_lt_zero.mpr (sqrt_pos.mpr (by positivity)), sqrt_pos.mpr (by positivity)⟩
  refine (((hasDerivAt_ellFromU_on_open hk hs h0).const_mul (-σt)).exp).congr_deriv ?_
  dsimp only
  rw [exp_neg_mul_ellFromU_zero hk.le hs.le σt, attenTaylorA1_def,
    show k * (1 + k) * s - k * (0 : ℝ) ^ 2 = k * (1 + k) * s by ring]
  field_simp [(by linarith : (1 + k : ℝ) ≠ 0)]; ring

/-- Ordinary first derivative of `u ↦ exp (-σt * ℓ(u))` at `u = 0`. -/
theorem deriv_exp_neg_mul_ellFromU_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (σt : ℝ) :
    deriv (fun u ↦ Real.exp (-σt * ellFromU k u s)) 0 =
      -attenTaylorA1 k σt s * Real.exp (-(k / (1 + k)) * σt * s) :=
  (hasDerivAt_exp_neg_mul_ellFromU_zero hk hs σt).deriv

/-- Ordinary second derivative of `u ↦ exp (-σt * ℓ(u))` at `u = 0`. -/
theorem deriv_deriv_exp_neg_mul_ellFromU_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (σt : ℝ) :
    deriv (deriv (fun u ↦ Real.exp (-σt * ellFromU k u s))) 0 =
      2 * attenTaylorA2 k σt s * Real.exp (-(k / (1 + k)) * σt * s) := by
  let D : ℝ → ℝ := fun v ↦ k * (1 + k) * s - k * v ^ 2
  let r : ℝ → ℝ := fun v ↦ (v + √(D v)) / (1 + k)
  let r' : ℝ → ℝ := fun v ↦ (1 - k * v / √(D v)) / (1 + k)
  let f : ℝ → ℝ := fun v ↦ Real.exp (-σt * ellFromU k v s)
  let f' : ℝ → ℝ := fun v ↦ -σt * (2 * r v * r' v) * f v
  have hU : Ioo (-√((1 + k) * s)) (√((1 + k) * s)) ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds
    ⟨neg_lt_zero.mpr (sqrt_pos.mpr (by positivity)), sqrt_pos.mpr (by positivity)⟩
  have hev : deriv f =ᶠ[𝓝 (0 : ℝ)] f' := Filter.Eventually.mono hU fun u hu ↦
    (((hasDerivAt_ellFromU_on_open hk hs hu).const_mul (-σt)).exp).deriv.trans
      (by dsimp [f', f]; ring)
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hD0 : 0 < D 0 := by dsimp [D]; norm_num; positivity
  have hDne : √(D 0) ≠ 0 := (sqrt_pos.mpr hD0).ne'
  have hD_deriv : HasDerivAt D 0 0 :=
    ((hasDerivAt_const 0 _).sub ((hasDerivAt_pow 2 0).const_mul k)).congr_deriv (by simp)
  have hsqrt : HasDerivAt (fun v ↦ √(D v)) 0 0 := by simpa using hD_deriv.sqrt hD0.ne'
  have hr : HasDerivAt r (1 / (1 + k)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).add hsqrt).div_const (1 + k)).congr_deriv (by ring)
  have hr' : HasDerivAt r' (-k / ((1 + k) * √(D 0))) 0 := by
    have hnum : HasDerivAt (fun v ↦ k * v) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have hdiv : HasDerivAt (fun v ↦ k * v / √(D v)) (k / √(D 0)) 0 :=
      (hnum.div hsqrt hDne).congr_deriv (by field_simp [hDne]; ring)
    exact (((hasDerivAt_const (0 : ℝ) 1).sub hdiv).div_const (1 + k)).congr_deriv
      (by field_simp; ring)
  have hf := hasDerivAt_exp_neg_mul_ellFromU_zero hk hs σt
  rw [show f' = (fun v ↦ -σt * (2 * (r * r') v)) * f from funext fun v ↦ by dsimp [f']; ring,
    ((((hr.mul hr').const_mul 2).const_mul (-σt)).mul hf).deriv]
  simp only [Pi.mul_apply, show r 0 = √(D 0) / (1 + k) by simp [r],
    show r' 0 = 1 / (1 + k) by simp [r'], attenTaylorA1_def, attenTaylorA2_def]
  field_simp [(by linarith : (1 + k : ℝ) ≠ 0), hDne]
  rw [ellFromU_zero hk.le hs.le, show √(k * (1 + k) * s) = √(D 0) by simp [D],
    show -(σt * (k / (1 + k) * s)) = -(σt * k * s / (1 + k)) by ring]
  dsimp [D]; rw [show k * (1 + k) * s - k * (0 : ℝ) ^ 2 = k * (1 + k) * s by ring,
    mul_assoc (_ * 2), Real.mul_self_sqrt (by positivity)]; ring

/-- Explicit formula for the second-order Taylor polynomial of `u ↦ exp (-σt * ℓ(u))` at `0`. -/
theorem taylorWithinEval_exp_neg_mul_ellFromU {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (σt u : ℝ) :
    taylorWithinEval (fun v ↦ Real.exp (-σt * ellFromU k v s)) 2 univ 0 u =
      Real.exp (-(k / (1 + k)) * σt * s) *
        (1 - attenTaylorA1 k σt s * u + attenTaylorA2 k σt s * u ^ 2) := by
  rw [TauCeti.taylorWithinEval_univ_two, exp_neg_mul_ellFromU_zero hk.le hs.le σt,
    deriv_exp_neg_mul_ellFromU_zero hk hs σt, deriv_deriv_exp_neg_mul_ellFromU_zero hk hs σt,
    sub_zero]; ring

/-- Second-order Taylor remainder bound `o(u^2)` for `u ↦ exp (-σt * ℓ(u))` around `u = 0`. -/
theorem exists_pos_abs_sub_exp_neg_mul_ellFromU_le {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (σt : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ, |u| < δ →
      |Real.exp (-σt * ellFromU k u s) -
        Real.exp (-(k / (1 + k)) * σt * s) *
          (1 - attenTaylorA1 k σt s * u + attenTaylorA2 k σt s * u ^ 2)| ≤ ε * u ^ 2 := by
  let a := min (√(k * s)) (√s)
  have ha : 0 < a := lt_min (sqrt_pos.mpr (mul_pos hk hs)) (sqrt_pos.mpr hs)
  have hsub : Icc (-a) a ⊆ Ioo (-√((1 + k) * s)) (√((1 + k) * s)) := fun z hz ↦ by
    have h1 : √(k * s) < √((1 + k) * s) := sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h2 : √s < √((1 + k) * s) := sqrt_lt_sqrt hs.le (by nlinarith)
    exact ⟨by linarith [hz.1, min_le_left (√(k * s)) (√s), h1],
      by linarith [hz.2, min_le_right (√(k * s)) (√s), h2]⟩
  have hcd : ∀ z ∈ Icc (-a) a, ContDiffAt ℝ 2 (fun v ↦ Real.exp (-σt * ellFromU k v s)) z :=
    fun z hz ↦ (contDiffAt_exp_neg_mul_ellFromU hk hs σt (hsub hz)).of_le (by simp)
  obtain ⟨δ, hδ, hbound⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hcd hε
  refine ⟨min δ a, lt_min hδ ha, fun u hu ↦ ?_⟩
  have h := hbound 0 ⟨neg_nonpos.mpr ha.le, ha.le⟩ u
    (let h := abs_lt.mp (hu.trans_le (min_le_right δ a)); ⟨h.1.le, h.2.le⟩)
    (by simpa using hu.trans_le (min_le_left δ a))
  rwa [sub_zero, taylorWithinEval_exp_neg_mul_ellFromU hk hs σt u] at h

/-! ### Approximate analytical angular flux and antiderivative `Ψ(t)` -/

/-- Linear coefficient `c₁ = b - a₁` in the cubic-Gaussian integrand. -/
def porousFluxC1 (b a₁ : ℝ) : ℝ := b - a₁

/-- Defining formula for `porousFluxC1`. -/
theorem porousFluxC1_def (b a₁ : ℝ) : porousFluxC1 b a₁ = b - a₁ := (rfl)

/-- Quadratic coefficient `c₂ = a₂ - a₁ * b` in the cubic-Gaussian integrand. -/
def porousFluxC2 (b a₁ a₂ : ℝ) : ℝ := a₂ - a₁ * b

/-- Defining formula for `porousFluxC2`. -/
theorem porousFluxC2_def (b a₁ a₂ : ℝ) : porousFluxC2 b a₁ a₂ = a₂ - a₁ * b := (rfl)

/-- Cubic coefficient `c₃ = a₂ * b` in the cubic-Gaussian integrand. -/
def porousFluxC3 (b a₂ : ℝ) : ℝ := a₂ * b

/-- Defining formula for `porousFluxC3`. -/
theorem porousFluxC3_def (b a₂ : ℝ) : porousFluxC3 b a₂ = a₂ * b := (rfl)

/-- Polynomial product identity grouping `(1 + b u) (1 - a₁ u + a₂ u^2)`. -/
theorem one_add_mul_poly_eq_cubic (b a₁ a₂ u : ℝ) :
    (1 + b * u) * (1 - a₁ * u + a₂ * u ^ 2) =
      1 + porousFluxC1 b a₁ * u + porousFluxC2 b a₁ a₂ * u ^ 2 + porousFluxC3 b a₂ * u ^ 3 := by
  rw [porousFluxC1_def, porousFluxC2_def, porousFluxC3_def]; ring

/-- Antiderivative `Ψ(t)` for `(1 + c₁ u + c₂ u^2 + c₃ u^3) √(α / π) exp (-α u^2)`. -/
def porousFluxAntideriv (α c₁ c₂ c₃ t : ℝ) : ℝ :=
  (2 * α + c₂) / (4 * α) * erf (√α * t) -
    (α * (c₁ + c₂ * t) + c₃ * (1 + α * t ^ 2)) / (2 * √π * α ^ (3 / 2 : ℝ)) *
      Real.exp (-α * t ^ 2)

/-- Defining formula for `porousFluxAntideriv`. -/
theorem porousFluxAntideriv_def (α c₁ c₂ c₃ t : ℝ) :
    porousFluxAntideriv α c₁ c₂ c₃ t =
      (2 * α + c₂) / (4 * α) * erf (√α * t) -
        (α * (c₁ + c₂ * t) + c₃ * (1 + α * t ^ 2)) / (2 * √π * α ^ (3 / 2 : ℝ)) *
          Real.exp (-α * t ^ 2) := (rfl)

/-- Exact derivative of the antiderivative `Ψ(t)` for `α > 0`. -/
theorem hasDerivAt_porousFluxAntideriv {α : ℝ} (hα : 0 < α) (c₁ c₂ c₃ t : ℝ) :
    HasDerivAt (porousFluxAntideriv α c₁ c₂ c₃)
      ((1 + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) * √(α / π) * Real.exp (-α * t ^ 2)) t := by
  have h1 : HasDerivAt (fun u ↦ (2 * α + c₂) / (4 * α) * erf (√α * u))
      ((2 * α + c₂) / (4 * α) * (2 / √π * Real.exp (-(√α * t) ^ 2) * √α)) t :=
    ((hasDerivAt_erf (√α * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (√α))).const_mul _
  have hP : HasDerivAt (fun u ↦ (α * (c₁ + c₂ * u) + c₃ * (1 + α * u ^ 2)) /
      (2 * √π * α ^ (3 / 2 : ℝ)))
      ((α * c₂ + c₃ * (α * (2 * t))) / (2 * √π * α ^ (3 / 2 : ℝ))) t := by
    have hA : HasDerivAt (fun u ↦ α * (c₁ + c₂ * u)) (α * c₂) t := by
      simpa using ((hasDerivAt_const t c₁).add ((hasDerivAt_id t).const_mul c₂)).const_mul α
    have hB : HasDerivAt (fun u ↦ c₃ * (1 + α * u ^ 2)) (c₃ * (α * (2 * t))) t := by
      simpa using ((hasDerivAt_const t 1).add ((hasDerivAt_pow 2 t).const_mul α)).const_mul c₃
    exact (hA.add hB).div_const _
  have hE : HasDerivAt (fun u ↦ Real.exp (-α * u ^ 2))
      (Real.exp (-α * t ^ 2) * (-α * (2 * t))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (-α)).exp
  rw [funext (porousFluxAntideriv_def α c₁ c₂ c₃)]
  refine (h1.sub (hP.mul hE)).congr_deriv ?_
  rw [show -(√α * t) ^ 2 = -α * t ^ 2 by rw [mul_pow, sq_sqrt hα.le]; ring,
    show α ^ (3 / 2 : ℝ) = α * √α by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hα, Real.rpow_one, Real.sqrt_eq_rpow], sqrt_div hα.le]
  field_simp [hα.ne', (sqrt_pos.mpr hα).ne', (sqrt_pos.mpr pi_pos).ne']
  ring_nf; rw [sq_sqrt hα.le]; ring

/-- Exact definite integral evaluation of the cubic-Gaussian polynomial via `Ψ`. -/
theorem integral_cubic_mul_gaussian {α : ℝ} (hα : 0 < α) (c₁ c₂ c₃ uMinus uPlus : ℝ) :
    ∫ u in uMinus..uPlus,
        (1 + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) * √(α / π) * Real.exp (-α * u ^ 2) =
      porousFluxAntideriv α c₁ c₂ c₃ uPlus - porousFluxAntideriv α c₁ c₂ c₃ uMinus :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_porousFluxAntideriv hα c₁ c₂ c₃ t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Approximate analytical ensemble-averaged angular flux in terms of `Ψ(u₊) - Ψ(u₋)`. -/
def porousAsympAngularFlux (α k ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  let s := x / μ; let b := asympBCoeff k ω s; let a₁ := attenTaylorA1 k σt s
  let a₂ := attenTaylorA2 k σt s; let c₁ := porousFluxC1 b a₁; let c₂ := porousFluxC2 b a₁ a₂
  let c₃ := porousFluxC3 b a₂
  asympNormC α k ω s * g μ * Real.exp (-(k / (1 + k)) * σt * s) *
    (porousFluxAntideriv α c₁ c₂ c₃ (asympUPlus k ω s) -
      porousFluxAntideriv α c₁ c₂ c₃ (asympUMinus k ω s))

/-- Defining formula for `porousAsympAngularFlux`. -/
theorem porousAsympAngularFlux_def (α k ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) :
    porousAsympAngularFlux α k ω σt g x μ =
      let s := x / μ; let b := asympBCoeff k ω s; let a₁ := attenTaylorA1 k σt s
      let a₂ := attenTaylorA2 k σt s; let c₁ := porousFluxC1 b a₁
      let c₂ := porousFluxC2 b a₁ a₂; let c₃ := porousFluxC3 b a₂
      asympNormC α k ω s * g μ * Real.exp (-(k / (1 + k)) * σt * s) *
        (porousFluxAntideriv α c₁ c₂ c₃ (asympUPlus k ω s) -
          porousFluxAntideriv α c₁ c₂ c₃ (asympUMinus k ω s)) := (rfl)

/-- Equivalence between `porousAsympAngularFlux` and integrating `asympLinearDensityU` against
the second-order Taylor polynomial of the exponential attenuation factor. -/
theorem porousAsympAngularFlux_eq_integral {α k : ℝ} (hα : 0 < α) (hk : 0 < k) (ω σt : ℝ)
    (g : ℝ → ℝ) {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ) :
    porousAsympAngularFlux α k ω σt g x μ =
      g μ * ∫ u, asympLinearDensityU α k ω u (x / μ) *
        taylorWithinEval (fun v ↦ Real.exp (-σt * ellFromU k v (x / μ))) 2 univ 0 u := by
  set s := x / μ; have hs : 0 < s := div_pos hx hμ
  set b := asympBCoeff k ω s; set a₁ := attenTaylorA1 k σt s; set a₂ := attenTaylorA2 k σt s
  set c₁ := porousFluxC1 b a₁; set c₂ := porousFluxC2 b a₁ a₂; set c₃ := porousFluxC3 b a₂
  have hu := asympUMinus_lt_asympUPlus (ω := ω) hk hs
  have hsupp : ∀ u ∉ Icc (asympUMinus k ω s) (asympUPlus k ω s),
      asympLinearDensityU α k ω u s *
        taylorWithinEval (fun v ↦ Real.exp (-σt * ellFromU k v s)) 2 univ 0 u = 0 :=
    fun u hu_mem ↦ by simp [asympLinearDensityU_def, hu_mem]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.le]
  have hcongr : ∫ u in asympUMinus k ω s..asympUPlus k ω s,
      asympLinearDensityU α k ω u s *
        taylorWithinEval (fun v ↦ Real.exp (-σt * ellFromU k v s)) 2 univ 0 u =
      ∫ u in asympUMinus k ω s..asympUPlus k ω s, (asympNormC α k ω s *
          Real.exp (-(k / (1 + k)) * σt * s)) *
        ((1 + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) * √(α / π) * Real.exp (-α * u ^ 2)) := by
    refine intervalIntegral.integral_congr fun u hu_mem ↦ ?_
    rw [asympLinearDensityU_def, indicator_of_mem (uIcc_of_le hu.le ▸ hu_mem),
      taylorWithinEval_exp_neg_mul_ellFromU hk hs]
    have hpoly := one_add_mul_poly_eq_cubic b a₁ a₂ u
    dsimp [c₁, c₂, c₃, b, a₁, a₂] at hpoly ⊢; rw [← hpoly]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cubic_mul_gaussian hα,
    porousAsympAngularFlux_def]; dsimp [c₁, c₂, c₃, b, a₁, a₂, s]; ring

private lemma tendsto_porousFluxAntideriv_term_zero (c₁ c₂ c₃ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun α ↦ (α * (c₁ + c₂ * t) + c₃ * (1 + α * t ^ 2)) /
      (2 * √π * α ^ (3 / 2 : ℝ)) * Real.exp (-α * t ^ 2)) atTop (𝓝 0) := by
  have hfac : ∀ᶠ α in atTop,
      (α * (c₁ + c₂ * t) + c₃ * (1 + α * t ^ 2)) /
          (2 * √π * α ^ (3 / 2 : ℝ)) * Real.exp (-α * t ^ 2) =
        ((c₁ + c₂ * t + c₃ * t ^ 2) / (2 * √π) * (α ^ (-(1 / 2 : ℝ))) +
          c₃ / (2 * √π) * (α ^ (-(3 / 2 : ℝ)))) * Real.exp (-α * t ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have h1 : α ^ (-(1 / 2 : ℝ)) = α / α ^ (3 / 2 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one α]
      rw [← Real.rpow_sub hα]; congr 1; norm_num
    rw [h1, show α ^ (-(3 / 2 : ℝ)) = 1 / α ^ (3 / 2 : ℝ) by rw [Real.rpow_neg hα.le, one_div]]
    field_simp [(Real.rpow_pos_of_pos hα _).ne', (sqrt_pos.mpr pi_pos).ne']; ring
  have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-α * t ^ 2)) atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (sq_pos_of_ne_zero ht)))).congr fun α ↦ congrArg Real.exp (by dsimp; ring)
  have h0 : Tendsto (fun α ↦ ((c₁ + c₂ * t + c₃ * t ^ 2) / (2 * √π) * (α ^ (-(1 / 2 : ℝ))) +
      c₃ / (2 * √π) * (α ^ (-(3 / 2 : ℝ)))) * Real.exp (-α * t ^ 2)) atTop (𝓝 0) := by
    simpa using ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _))).mul hexp
  exact h0.congr' (hfac.mono fun _ h ↦ h.symm)

private lemma tendsto_porousFluxAntideriv_of_sign (c₁ c₂ c₃ : ℝ) {t L : ℝ} (ht : t ≠ 0)
    (herf : Tendsto (fun α ↦ erf (√α * t)) atTop (𝓝 L)) :
    Tendsto (fun α ↦ porousFluxAntideriv α c₁ c₂ c₃ t) atTop (𝓝 (1 / 2 * L)) := by
  have hev : ∀ᶠ α in atTop, (2 * α + c₂) / (4 * α) = 1 / 2 + c₂ / 4 * α⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα; field_simp [hα.ne']; ring
  have hlim : Tendsto (fun α : ℝ ↦ 1 / 2 + c₂ / 4 * α⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_inv_atTop_zero.const_mul _)
  have hcoeff := hlim.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using ((hcoeff.mul herf).sub (tendsto_porousFluxAntideriv_term_zero c₁ c₂ c₃ ht)).congr
    fun α ↦ (porousFluxAntideriv_def α c₁ c₂ c₃ t).symm

/-- Atomic-mix limit of the approximate analytical angular flux as `α → ∞`. -/
theorem tendsto_porousAsympAngularFlux_atTop {k : ℝ} (hk : 0 < k) (ω σt : ℝ) (g : ℝ → ℝ)
    {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ) :
    Tendsto (fun α ↦ porousAsympAngularFlux α k ω σt g x μ) atTop
      (𝓝 (g μ * Real.exp (-(k / (1 + k)) * σt * (x / μ)))) := by
  set s := x / μ; have hs : 0 < s := div_pos hx hμ
  set b := asympBCoeff k ω s; set a₁ := attenTaylorA1 k σt s; set a₂ := attenTaylorA2 k σt s
  set c₁ := porousFluxC1 b a₁; set c₂ := porousFluxC2 b a₁ a₂; set c₃ := porousFluxC3 b a₂
  have hsq : Tendsto sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun v ↦ (sqrt_eq_rpow v).symm
  have hPsi : Tendsto (fun α ↦ porousFluxAntideriv α c₁ c₂ c₃ (asympUPlus k ω s) -
      porousFluxAntideriv α c₁ c₂ c₃ (asympUMinus k ω s)) atTop (𝓝 1) := by
    have hP := tendsto_porousFluxAntideriv_of_sign c₁ c₂ c₃
      (zero_lt_asympUPlus (k := k) (ω := ω) hs).ne'
      (tendsto_erf_atTop.comp (hsq.atTop_mul_const (zero_lt_asympUPlus (k := k) (ω := ω) hs)))
    have hN := tendsto_porousFluxAntideriv_of_sign c₁ c₂ c₃
      (asympUMinus_lt_zero (ω := ω) hk hs).ne
      (tendsto_erf_atBot.comp (hsq.atTop_mul_const_of_neg (asympUMinus_lt_zero (ω := ω) hk hs)))
    convert hP.sub hN using 2; norm_num
  have hprod := ((tendsto_asympNormC hk hs (ω := ω)).mul_const
    (g μ * Real.exp (-(k / (1 + k)) * σt * s))).mul hPsi
  simp only [one_mul, mul_one] at hprod
  exact hprod.congr fun α ↦ by
    rw [porousAsympAngularFlux_def]; dsimp [c₁, c₂, c₃, b, a₁, a₂, s]; ring

/-! ### Section 3 errata witnesses -/

/-- Literal ensemble-averaged angular flux using the spurious `1 / μ` attenuation exponent. -/
def literalPorousAngularFlux (α β ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  g μ * ∫ ℓ, Real.exp (-σt * ℓ / μ) ∂(transitMeasureA α β ω (x / μ))

/-- Defining formula for `literalPorousAngularFlux`. -/
theorem literalPorousAngularFlux_def (α β ω σt : ℝ) (g : ℝ → ℝ) (x μ : ℝ) :
    literalPorousAngularFlux α β ω σt g x μ =
      g μ * ∫ ℓ, Real.exp (-σt * ℓ / μ) ∂(transitMeasureA α β ω (x / μ)) := (rfl)

/-- Counterexample witness showing the literal `exp (-σt * ℓ / μ)` formula disagrees with the
Boltzmann ODE solution on a uniform absorber slab at oblique angle `μ = 1 / 2`. -/
theorem literalRealizationFlux_erratum_witness :
    let A_set : Set ℝ := Set.univ; let g : ℝ → ℝ := fun _ ↦ 1
    let σt : ℝ := 1; let x : ℝ := 1; let μ : ℝ := 1 / 2
    let ℓ : ℝ := (1 / μ) * ∫ x' in (0 : ℝ)..x, Set.indicator A_set 1 x'
    ℓ = 2 ∧ realizationAngularFlux g A_set σt x μ = Real.exp (-2) ∧
      g μ * Real.exp (-σt * ℓ / μ) = Real.exp (-4) ∧
      g μ * Real.exp (-σt * ℓ / μ) ≠ realizationAngularFlux g A_set σt x μ := by
  intro A_set g σt x μ ℓ
  have hℓ : ℓ = 2 := by simp [ℓ, A_set, x, μ]
  have hreal : realizationAngularFlux g A_set σt x μ = Real.exp (-2) := by
    rw [realizationAngularFlux_eq_exp_neg_mul, ← show ℓ = (1 / μ) *
      ∫ x' in (0 : ℝ)..x, Set.indicator A_set 1 x' from rfl, hℓ]; norm_num [g, σt]
  have hlit : g μ * Real.exp (-σt * ℓ / μ) = Real.exp (-4) := by rw [hℓ]; norm_num [g, σt, μ]
  exact ⟨hℓ, hreal, hlit, by rw [hreal, hlit, ne_eq, Real.exp_eq_exp]; norm_num⟩

/-- Counterexample witness showing the literal `exp (-σt * ℓ / μ)` ensemble integral disagrees
with both the exact `porousAngularFlux` and the atomic-mix limit at `μ = 1 / 2`. -/
theorem literalPorousAngularFlux_erratum_witness :
    porousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) = Real.exp (-2) ∧
      literalPorousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) = Real.exp (-4) ∧
      literalPorousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) ≠
        porousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) := by
  have hex : porousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) = Real.exp (-2) := by
    rw [porousAngularFlux_eq le_rfl le_rfl zero_le_one le_rfl 1 (fun _ ↦ 1) zero_le_one
      (by norm_num), show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num]
    have h0 : ∀ ℓ, transitDensityA 0 0 1 ℓ 2 = 0 := fun ℓ ↦ if hℓ : ℓ ∈ Ioo 0 (2 : ℝ) then by
      simp [transitDensityA_def, transitDensityAA_of_mem hℓ] else transitDensityA_of_notMem hℓ
    simp_rw [h0, zero_mul, MeasureTheory.integral_zero]; norm_num
  have hlit : literalPorousAngularFlux 0 0 1 1 (fun _ ↦ 1) 1 (1 / 2) = Real.exp (-4) := by
    have hAA0 : ∀ ℓ, transitDensityAA 0 0 ℓ 2 = 0 := fun ℓ ↦ by
      by_cases hℓ : ℓ ∈ Ioo 0 (2 : ℝ) <;> simp [hℓ]
    have hm : transitMeasureA 0 0 1 (1 / (1 / 2 : ℝ)) = Measure.dirac 2 := by
      rw [transitMeasureA_def, show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num,
        show transitMeasureAA 0 0 2 = Measure.dirac 2 by simp [transitMeasureAA_def, hAA0]]; simp
    rw [literalPorousAngularFlux_def, hm, integral_dirac]; norm_num
  exact ⟨hex, hlit, by rw [hex, hlit, ne_eq, Real.exp_eq_exp]; norm_num⟩

/-- Positive-rate atomic-mix contrast showing `literalPorousAngularFlux` at `μ = 1 / 2`
converges to `exp (-2)` instead of `exp (-1)` as `α → ∞`. -/
theorem tendsto_literalPorousAngularFlux_atTop_erratum :
    Tendsto (fun α ↦ literalPorousAngularFlux α (1 * α) (1 / 2) 1 (fun _ ↦ 1) 1 (1 / 2))
      atTop (𝓝 (Real.exp (-2))) ∧
      Tendsto (fun α ↦ porousAngularFlux α (1 * α) (1 / 2) 1 (fun _ ↦ 1) 1 (1 / 2))
        atTop (𝓝 (Real.exp (-1))) ∧
      Real.exp (-2 : ℝ) ≠ Real.exp (-1) := by
  have hlim (σt : ℝ) :
      Tendsto (fun α ↦ porousAngularFlux α (1 * α) (1 / 2) σt (fun _ ↦ 1) 1 (1 / 2))
        atTop (𝓝 (Real.exp (-σt))) := by
    convert tendsto_porousAngularFlux_atTop (k := 1) (ω := 1 / 2) one_pos
      (by constructor <;> norm_num) σt (fun _ ↦ 1) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      using 2; norm_num; ring
  have h1 : Tendsto (fun α ↦ literalPorousAngularFlux α (1 * α) (1 / 2) 1 (fun _ ↦ 1) 1 (1 / 2))
      atTop (𝓝 (Real.exp (-2))) := (hlim 2).congr fun α ↦ by
    simp only [literalPorousAngularFlux_def, porousAngularFlux_def]
    congr 2; ext ℓ; congr 1; ring
  exact ⟨h1, by simpa using hlim 1, by rw [ne_eq, Real.exp_eq_exp]; norm_num⟩

/-- Counterexample witness showing the literal left-hand side `exp (-σt * u)` disagrees with
`exp (-σt * ℓ(u))` at `u = 0`. -/
theorem literalAttenTaylorLHS_erratum_witness :
    Real.exp (-1 * (0 : ℝ)) = 1 ∧
      Real.exp (-1 * ellFromU 1 0 (1 / 1)) = Real.exp (-(1 / 2)) ∧
      Real.exp (-1 * (0 : ℝ)) ≠ Real.exp (-1 * ellFromU 1 0 (1 / 1)) := by
  have h2 : Real.exp (-1 * ellFromU 1 0 (1 / 1)) = Real.exp (-(1 / 2)) := by
    rw [div_one, ellFromU_zero zero_le_one zero_le_one]; norm_num
  exact ⟨by norm_num, h2, by rw [h2, ne_eq, ← Real.exp_zero, Real.exp_eq_exp]; norm_num⟩

end Papers.arxiv_2412_19359

end
