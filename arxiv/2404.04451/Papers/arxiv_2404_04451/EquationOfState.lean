module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gas Mixture Equations of State and Single-Pipe Conservation Laws

This module formalizes the single-pipe isothermal Euler and heterogeneous multi-component gas
mixture conservation laws together with the general implicit and linear-compressibility explicit
equations of state (EOS) under standard Lean axioms.

For a gas mixture of `n` constituents with partial densities `d : Fin n → ℝ`, we define the total
density, component mass fractions, total and partial mass fluxes, individual component densities,
and volumetric fractions, and establish their algebraic conversion identities, simplex bounds,
equal-two-gas mixture benchmarks, and the Darcy-Weisbach turbulent drag flux reformulation.

For constituent pressure-density mappings `π α` acting continuously, strictly monotonically, and
bijectively on `(0, ∞)`, we construct the inverse pressure-to-density maps `invPressureDensityMap`,
establish their strict monotonicity, continuity on `(0, ∞)`, and boundary limits as `p → ∞` and
`p → 0⁺`, and prove that the implicit mixture equation of state admits a unique positive pressure
`p > 0`. Under linear approximations `Z α (p) = 1 + a α * p` of constituent compressibility
factors, we derive the closed-form mixture pressure `linearMixturePressure`, prove its equivalence
with the implicit volume-fraction condition, establish positivity and variable sound-speed
differentiation with respect to total density at fixed composition, and specialize the implicit
uniqueness theorem to ideal gas mixtures. Finally, we formalize the 1D isothermal Euler,
advection-diffusion, mass-flux, and non-ideal single-pipe PDE conservation systems and prove
their equivalence and total mass conservation via summation of species conservation laws.

## Main declarations

* `Papers.arxiv_2404_04451.totalDensity`, `Papers.arxiv_2404_04451.massFraction`:
  total mixture density and constituent mass fractions with simplex and scaling identities.
* `Papers.arxiv_2404_04451.massFlux`, `Papers.arxiv_2404_04451.partialMassFlux`,
  `Papers.arxiv_2404_04451.darcyDrag_eq_flux_form`: per-area total and partial mass fluxes and
  the Darcy-Weisbach friction rewrite (together with its sign-sharpness counterexample).
* `Papers.arxiv_2404_04451.individualDensity`, `Papers.arxiv_2404_04451.volumetricFraction`:
  constituent individual densities and volumetric fractions, conversion relations, and the
  equal-two-gas mixture benchmark.
* `Papers.arxiv_2404_04451.invPressureDensityMap`,
  `Papers.arxiv_2404_04451.implicitMixtureVolumeSum`,
  `Papers.arxiv_2404_04451.existsUnique_implicitMixturePressure`: inverse constituent
  pressure-density maps and existence and uniqueness of positive mixture pressure on `(0, ∞)`.
* `Papers.arxiv_2404_04451.linearCompressibility`,
  `Papers.arxiv_2404_04451.individualDensityEOS`,
  `Papers.arxiv_2404_04451.idealMixturePressure`,
  `Papers.arxiv_2404_04451.linearMixturePressure`,
  `Papers.arxiv_2404_04451.hasDerivAt_linearMixturePressure_density`: linear compressibility
  factor, explicit mixture pressure, equivalence with the implicit EOS, and variable wave-speed
  derivative.
* `Papers.arxiv_2404_04451.SatisfiesHomogeneousEulerPDE`,
  `Papers.arxiv_2404_04451.SatisfiesMixtureAdvectionDiffusionPDE`,
  `Papers.arxiv_2404_04451.SatisfiesMixtureFluxPDE`,
  `Papers.arxiv_2404_04451.SatisfiesNonIdealPipePDE`,
  `Papers.arxiv_2404_04451.total_mass_conservation_of_species_flux`: single-pipe PDE
  conservation systems, zero-diffusion/kinetic reduction, non-ideal flux equivalence, and total
  mass conservation.

## Source correspondence

* `\label{sec:onepipe}` (Section 2.1, Gas Mixture Flow in a Pipe):
  - `\label{eq:gaspde0}`, `\label{eq:gaspde0a}`–`\label{eq:gaspde0c}`:
    `SatisfiesHomogeneousEulerPDE`, `SatisfiesHomogeneousHorizontalEulerPDE`,
    `homogeneousWaveSpeed`, `sq_homogeneousWaveSpeed`,
    `satisfiesHomogeneousEulerPDE_iff_horizontal_of_deriv_zero`, `darcyDrag_eq_flux_form`.
  - `\label{eq:multigaspde0}`, `\label{eq:multigaspde0a}`–`\label{eq:multigaspde0b}`:
    `SatisfiesMixtureAdvectionDiffusionPDE`.
  - `\label{eq:multigaspde1}`, `\label{eq:multigaspde1a}`–`\label{eq:multigaspde1b}`:
    `SatisfiesMixtureFluxPDE`, `species_flux_pde_of_zero_diffusion`,
    `momentum_flux_pde_of_zero_kinetic`, `total_mass_conservation_of_species_flux`.
* `\label{sec:EOS}` (Section 2.2, Equation of State Modeling):
  - `\label{eq:pressure-density_maps}`, `\label{eq:pressure_equivalence}`:
    `invPressureDensityMap`, `bijOn_invPressureDensityMap`, `apply_invPressureDensityMap`,
    `invPressureDensityMap_apply`, `strictMonoOn_invPressureDensityMap`,
    `continuousOn_invPressureDensityMap`, `tendsto_invPressureDensityMap_atTop`,
    `tendsto_invPressureDensityMap_nhdsGT_zero`.
  - `\label{eq:density_relations}`, `\label{eq:fraction_sums}`:
    `totalDensity`, `massFraction`, `individualDensity`, `volumetricFraction`,
    `sum_massFraction_eq_one`, `partialDensity_eq_volumetricFraction_mul_individualDensity`,
    `individualDensity_eq_partialDensity_div_volumetricFraction`,
    `volumetricFraction_eq_partialDensity_div_individualDensity`,
    `individualDensity_two_equal_mixture_zero`, `individualDensity_two_equal_mixture_one`,
    `individualDensity_two_equal_mixture_eq_two_mul`.
  - `\label{eq:EOS_for_mixture}` and existence/uniqueness derivation:
    `implicitMixtureVolumeSum`, `sum_volumetricFraction_eq_one_iff_implicitMixtureEOS`,
    `strictAntiOn_implicitMixtureVolumeSum`, `tendsto_implicitMixtureVolumeSum_atTop`,
    `tendsto_implicitMixtureVolumeSum_nhdsGT_zero`, `existsUnique_implicitMixturePressure`.
  - `\label{eq:individual_EOS}`, `\label{eq:explicit_pressure}`:
    `individualDensityEOS`, `linearCompressibility`, `idealMixturePressure`,
    `linearMixturePressure`, `linearCompressibilityEOS_iff_eq_linearMixturePressure`,
    `linearMixturePressure_pos`, `hasDerivAt_linearMixturePressure_density`,
    `existsUnique_idealMixturePressure`, `idealMixturePressure_unique_eq`.
  - `\label{eq:multigaspde2}`, `\label{eq:multigaspde2a}`–`\label{eq:multigaspde2c}`:
    `SatisfiesNonIdealPipePDE`, `satisfiesNonIdealPipePDE_iff_satisfiesMixtureFluxPDE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04451

open scoped Topology

/-! ### Mixture Densities, Mass Fractions, Volumetric Fractions, and Mass Fluxes -/

section DensitiesAndFractions

/-- Total density `d = ∑ α, d α` of an `n`-component gas mixture from its partial densities `d`. -/
def totalDensity {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∑ α, d α

lemma totalDensity_def {n : ℕ} (d : Fin n → ℝ) :
    totalDensity d = ∑ α, d α := by
  rfl

@[simp]
lemma totalDensity_zero (n : ℕ) :
    totalDensity (0 : Fin n → ℝ) = 0 := by
  simp [totalDensity]

@[simp]
lemma totalDensity_add {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    totalDensity (d₁ + d₂) = totalDensity d₁ + totalDensity d₂ := by
  simp [totalDensity, Finset.sum_add_distrib]

@[simp]
lemma totalDensity_smul {n : ℕ} (c : ℝ) (d : Fin n → ℝ) :
    totalDensity (c • d) = c * totalDensity d := by
  simp [totalDensity, Finset.mul_sum]

@[simp]
lemma totalDensity_fun_mul_left {n : ℕ} (c : ℝ) (d : Fin n → ℝ) :
    totalDensity (fun α ↦ c * d α) = c * totalDensity d := by
  simp [totalDensity, Finset.mul_sum]

/-- If all partial densities are nonnegative, the total mixture density is nonnegative. -/
lemma totalDensity_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ α, 0 ≤ d α) :
    0 ≤ totalDensity d :=
  Finset.sum_nonneg fun α _ ↦ hd α

/-- If all partial densities are nonnegative and at least one constituent has strictly positive
partial density, the total mixture density is strictly positive. -/
lemma totalDensity_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ α, 0 ≤ d α) (hex : ∃ α, 0 < d α) :
    0 < totalDensity d := by
  rcases hex with ⟨α₀, hα₀⟩
  exact Finset.sum_pos' (fun α _ ↦ hd α) ⟨α₀, Finset.mem_univ α₀, hα₀⟩

/-- Strictly positive total mixture density implies at least one constituent has strictly positive
partial density. -/
lemma exists_pos_of_totalDensity_pos {n : ℕ} {d : Fin n → ℝ} (hpos : 0 < totalDensity d) :
    ∃ α, 0 < d α := by
  by_contra! hle
  have hnonpos : totalDensity d ≤ 0 := Finset.sum_nonpos fun α _ ↦ hle α
  linarith

/-- If all partial densities are nonnegative, each partial density is bounded above by the total
mixture density. -/
lemma le_totalDensity {n : ℕ} {d : Fin n → ℝ} (hd : ∀ β, 0 ≤ d β) (α : Fin n) :
    d α ≤ totalDensity d :=
  Finset.single_le_sum (fun β _ ↦ hd β) (Finset.mem_univ α)

/-- Mass fraction (concentration) `c α = d α / d` of constituent `α` in a gas mixture with partial
densities `d`. -/
noncomputable def massFraction {n : ℕ} (d : Fin n → ℝ) (α : Fin n) : ℝ :=
  d α / totalDensity d

lemma massFraction_def {n : ℕ} (d : Fin n → ℝ) (α : Fin n) :
    massFraction d α = d α / totalDensity d := by
  rfl

@[simp]
lemma massFraction_zero (n : ℕ) (α : Fin n) :
    massFraction (0 : Fin n → ℝ) α = 0 := by
  simp [massFraction]

/-- The constituent mass fractions sum to `1` whenever the total mixture density is nonzero. -/
lemma sum_massFraction_eq_one {n : ℕ} {d : Fin n → ℝ} (hd : totalDensity d ≠ 0) :
    ∑ α, massFraction d α = 1 := by
  simp only [massFraction, ← Finset.sum_div, ← totalDensity_def]
  exact div_self hd

/-- Recovering the partial density `d α` from its mass fraction and total mixture density. -/
@[simp]
lemma massFraction_mul_totalDensity {n : ℕ} {d : Fin n → ℝ} (hd : totalDensity d ≠ 0)
    (α : Fin n) :
    massFraction d α * totalDensity d = d α :=
  div_mul_cancel₀ (d α) hd

/-- Recovering the partial density `d α` by multiplying total mixture density on the left. -/
lemma totalDensity_mul_massFraction {n : ℕ} {d : Fin n → ℝ} (hd : totalDensity d ≠ 0)
    (α : Fin n) :
    totalDensity d * massFraction d α = d α := by
  rw [mul_comm, massFraction_mul_totalDensity hd]

/-- Nonnegativity of the mass fraction of constituent `α` for nonnegative partial densities. -/
lemma massFraction_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ β, 0 ≤ d β) (α : Fin n) :
    0 ≤ massFraction d α :=
  div_nonneg (hd α) (totalDensity_nonneg hd)

/-- Upper bound `massFraction d α ≤ 1` when all partial densities are nonnegative and total density
is strictly positive. -/
lemma massFraction_le_one {n : ℕ} {d : Fin n → ℝ} (hd : ∀ β, 0 ≤ d β)
    (hpos : 0 < totalDensity d) (α : Fin n) :
    massFraction d α ≤ 1 :=
  (div_le_one hpos).mpr (le_totalDensity hd α)

/-- Every constituent mass fraction lies in `[0, 1]` when partial densities are nonnegative and
total density is strictly positive. -/
lemma massFraction_mem_Icc {n : ℕ} {d : Fin n → ℝ} (hd : ∀ β, 0 ≤ d β)
    (hpos : 0 < totalDensity d) (α : Fin n) :
    massFraction d α ∈ Set.Icc 0 1 :=
  ⟨massFraction_nonneg hd α, massFraction_le_one hd hpos α⟩

/-- Scale invariance of constituent mass fractions under nonzero scalar multiplication of the
partial density vector. -/
lemma massFraction_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (d : Fin n → ℝ) (α : Fin n) :
    massFraction (c • d) α = massFraction d α := by
  simp [massFraction, mul_div_mul_left _ _ hc]

/-- Scale invariance of constituent mass fractions under pointwise nonzero scaling. -/
lemma massFraction_fun_mul_left {n : ℕ} {c : ℝ} (hc : c ≠ 0) (d : Fin n → ℝ) (α : Fin n) :
    massFraction (fun β ↦ c * d β) α = massFraction d α := by
  simpa only [Pi.smul_def, smul_eq_mul] using massFraction_smul hc d α

/-- Per-area total mass flux `φ = v * d` of a gas with total density `d` and flow velocity `v`. -/
def massFlux (d v : ℝ) : ℝ :=
  v * d

lemma massFlux_def (d v : ℝ) :
    massFlux d v = v * d := by
  rfl

@[simp]
lemma massFlux_zero_left (v : ℝ) :
    massFlux 0 v = 0 := by
  simp [massFlux]

@[simp]
lemma massFlux_zero_right (d : ℝ) :
    massFlux d 0 = 0 := by
  simp [massFlux]

/-- Per-area partial mass flux `φ α = v * d α` of gas constituent `α` moving at velocity `v`. -/
def partialMassFlux {n : ℕ} (d : Fin n → ℝ) (v : ℝ) (α : Fin n) : ℝ :=
  v * d α

lemma partialMassFlux_def {n : ℕ} (d : Fin n → ℝ) (v : ℝ) (α : Fin n) :
    partialMassFlux d v α = v * d α := by
  rfl

@[simp]
lemma partialMassFlux_zero_velocity {n : ℕ} (d : Fin n → ℝ) (α : Fin n) :
    partialMassFlux d 0 α = 0 := by
  simp [partialMassFlux]

/-- Summing the partial mass fluxes over all constituents recovers the total mixture mass flux. -/
@[simp]
lemma sum_partialMassFlux_eq_massFlux {n : ℕ} (d : Fin n → ℝ) (v : ℝ) :
    ∑ α, partialMassFlux d v α = massFlux (totalDensity d) v := by
  simp [partialMassFlux, massFlux, totalDensity, Finset.mul_sum]

/-- Each partial mass flux equals the constituent mass fraction multiplied by the total mass flux
whenever total density is nonzero. -/
lemma partialMassFlux_eq_massFraction_mul_massFlux {n : ℕ} {d : Fin n → ℝ}
    (hd : totalDensity d ≠ 0) (v : ℝ) (α : Fin n) :
    partialMassFlux d v α = massFraction d α * massFlux (totalDensity d) v := by
  rw [partialMassFlux, massFlux, massFraction]
  field_simp

/-- Darcy-Weisbach turbulent friction rewrite: for strictly positive density `0 < d`, the velocity
drag factor `d * v * |v|` equals `|φ| * φ / d` where `φ = massFlux d v`. -/
theorem darcyDrag_eq_flux_form {d v : ℝ} (hd : 0 < d) :
    d * v * |v| = |massFlux d v| * massFlux d v / d := by
  have hd_ne : d ≠ 0 := hd.ne'
  rw [massFlux, abs_mul, abs_of_pos hd]
  field_simp

/-- Sharpness of `0 < d` in `darcyDrag_eq_flux_form`: when `d < 0` and `v ≠ 0`, `d * v * |v|` and
`|massFlux d v| * massFlux d v / d` have opposite nonzero signs and therefore are not equal. -/
theorem darcyDrag_ne_flux_form_of_neg {d v : ℝ} (hd : d < 0) (hv : v ≠ 0) :
    d * v * |v| ≠ |massFlux d v| * massFlux d v / d := by
  have hd_ne : d ≠ 0 := hd.ne
  have hcalc : |massFlux d v| * massFlux d v / d = -(d * v * |v|) := by
    rw [massFlux, abs_mul, abs_of_neg hd]
    field_simp
  rw [hcalc]
  intro heq
  have hzero : d * v * |v| = 0 := by linarith
  have hmul : d * v ≠ 0 := mul_ne_zero hd_ne hv
  exact mul_ne_zero hmul (abs_ne_zero.mpr hv) hzero

/-- Individual density `ρ α = d α / γ α` of constituent `α` within the fraction `γ α` of unit
volume that it occupies in the mixture. -/
noncomputable def individualDensity {n : ℕ} (d γ : Fin n → ℝ) (α : Fin n) : ℝ :=
  d α / γ α

lemma individualDensity_def {n : ℕ} (d γ : Fin n → ℝ) (α : Fin n) :
    individualDensity d γ α = d α / γ α := by
  rfl

/-- Volumetric fraction `γ α = d α / ρ α` of a unit volume occupied by constituent `α` with
partial density `d α` and individual density `ρ α`. -/
noncomputable def volumetricFraction {n : ℕ} (d ρ : Fin n → ℝ) (α : Fin n) : ℝ :=
  d α / ρ α

lemma volumetricFraction_def {n : ℕ} (d ρ : Fin n → ℝ) (α : Fin n) :
    volumetricFraction d ρ α = d α / ρ α := by
  rfl

/-- Conversion relation `d α = γ α * ρ α` recovering partial density from volumetric fraction and
individual density when `γ α ≠ 0`. -/
lemma partialDensity_eq_volumetricFraction_mul_individualDensity {n : ℕ} (d γ : Fin n → ℝ)
    {α : Fin n} (hγ : γ α ≠ 0) :
    d α = γ α * individualDensity d γ α := by
  rw [individualDensity, mul_div_cancel₀ _ hγ]

/-- Conversion relation `d α = γ α * ρ α` recovering partial density from volumetric fraction and
nonzero individual density `ρ α ≠ 0`. -/
lemma partialDensity_eq_volumetricFraction_mul {n : ℕ} (d ρ : Fin n → ℝ)
    {α : Fin n} (hρ : ρ α ≠ 0) :
    d α = volumetricFraction d ρ α * ρ α := by
  rw [volumetricFraction, div_mul_cancel₀ _ hρ]

/-- Conversion relation `ρ α = d α / γ α` deduced from `d α = γ α * ρ α` under `γ α ≠ 0`. -/
theorem individualDensity_eq_partialDensity_div_volumetricFraction {n : ℕ}
    {d γ ρ : Fin n → ℝ} {α : Fin n} (hγ : γ α ≠ 0) (hd : d α = γ α * ρ α) :
    ρ α = individualDensity d γ α := by
  rw [individualDensity, hd, mul_div_cancel_left₀ _ hγ]

/-- Conversion relation `γ α = d α / ρ α` deduced from `d α = γ α * ρ α` under `ρ α ≠ 0`. -/
theorem volumetricFraction_eq_partialDensity_div_individualDensity {n : ℕ}
    {d γ ρ : Fin n → ℝ} {α : Fin n} (hρ : ρ α ≠ 0) (hd : d α = γ α * ρ α) :
    γ α = volumetricFraction d ρ α := by
  rw [volumetricFraction, hd, mul_div_cancel_right₀ _ hρ]

/-- Mutual equivalence of the three density-volume conversion relations `d α = γ α * ρ α`,
`ρ α = individualDensity d γ α`, and `γ α = volumetricFraction d ρ α` when `γ α ≠ 0` and
`ρ α ≠ 0`. -/
theorem density_conversion_tfae {n : ℕ} {d γ ρ : Fin n → ℝ} {α : Fin n}
    (hγ : γ α ≠ 0) (hρ : ρ α ≠ 0) :
    (d α = γ α * ρ α ↔ ρ α = individualDensity d γ α) ∧
      (d α = γ α * ρ α ↔ γ α = volumetricFraction d ρ α) := by
  refine ⟨⟨individualDensity_eq_partialDensity_div_volumetricFraction hγ, fun h ↦ ?_⟩,
    ⟨volumetricFraction_eq_partialDensity_div_individualDensity hρ, fun h ↦ ?_⟩⟩
  · rw [h, ← partialDensity_eq_volumetricFraction_mul_individualDensity d γ hγ]
  · rw [h, ← partialDensity_eq_volumetricFraction_mul d ρ hρ]

/-- Non-additivity benchmark for an equal two-gas mixture: when `d = ![dTot / 2, dTot / 2]` and
`γ = ![1 / 2, 1 / 2]`, the first constituent's individual density equals `dTot`. -/
lemma individualDensity_two_equal_mixture_zero (dTot : ℝ) :
    individualDensity ![dTot / 2, dTot / 2] ![1 / 2, 1 / 2] 0 = dTot := by
  simp [individualDensity]

/-- Non-additivity benchmark for an equal two-gas mixture: when `d = ![dTot / 2, dTot / 2]` and
`γ = ![1 / 2, 1 / 2]`, the second constituent's individual density equals `dTot`. -/
lemma individualDensity_two_equal_mixture_one (dTot : ℝ) :
    individualDensity ![dTot / 2, dTot / 2] ![1 / 2, 1 / 2] 1 = dTot := by
  simp [individualDensity]

/-- Non-additivity benchmark for an equal two-gas mixture: for each constituent `α : Fin 2`,
`individualDensity ![dTot / 2, dTot / 2] ![1 / 2, 1 / 2] α = 2 * (![dTot / 2, dTot / 2] α)`. -/
theorem individualDensity_two_equal_mixture_eq_two_mul (dTot : ℝ) (α : Fin 2) :
    individualDensity ![dTot / 2, dTot / 2] ![1 / 2, 1 / 2] α =
      2 * (![dTot / 2, dTot / 2] α) := by
  fin_cases α <;> simp [individualDensity] <;> ring

end DensitiesAndFractions

/-! ### General Pressure–Density Mappings and Implicit Mixture Equation of State -/

section ImplicitMixtureEOS

/-- Inverse pressure-to-density mapping `π⁻¹` on `(0, ∞)` associated with a constituent
pressure-density mapping `π : ℝ → ℝ`, constructed via `Function.invFunOn π (Set.Ioi 0)`. -/
noncomputable def invPressureDensityMap (π : ℝ → ℝ) (p : ℝ) : ℝ :=
  Function.invFunOn π (Set.Ioi 0) p

lemma invPressureDensityMap_def (π : ℝ → ℝ) (p : ℝ) :
    invPressureDensityMap π p = Function.invFunOn π (Set.Ioi 0) p := by
  rfl

/-- Right-inverse law `π (π⁻¹ (p)) = p` for positive pressure `0 < p` when `π` maps `(0, ∞)`
bijectively onto `(0, ∞)`. -/
lemma apply_invPressureDensityMap {π : ℝ → ℝ} (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0))
    {p : ℝ} (hp : 0 < p) :
    π (invPressureDensityMap π p) = p :=
  hbij.surjOn.rightInvOn_invFunOn hp

/-- Left-inverse law `π⁻¹ (π (ρ)) = ρ` for positive individual density `0 < ρ` when `π` maps
`(0, ∞)` bijectively onto `(0, ∞)`. -/
lemma invPressureDensityMap_apply {π : ℝ → ℝ} (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    invPressureDensityMap π (π ρ) = ρ :=
  hbij.injOn.leftInvOn_invFunOn hρ

/-- Positivity `0 < π⁻¹ (p)` for positive pressure `0 < p` when `π` maps `(0, ∞)` bijectively onto
`(0, ∞)`. -/
lemma invPressureDensityMap_pos {π : ℝ → ℝ} (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0))
    {p : ℝ} (hp : 0 < p) :
    0 < invPressureDensityMap π p :=
  hbij.surjOn.mapsTo_invFunOn hp

/-- The inverse pressure-density mapping `invPressureDensityMap π` maps `(0, ∞)` bijectively onto
`(0, ∞)`. -/
theorem bijOn_invPressureDensityMap {π : ℝ → ℝ} (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0)) :
    Set.BijOn (invPressureDensityMap π) (Set.Ioi 0) (Set.Ioi 0) :=
  hbij.invOn_invFunOn.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo

/-- Strict monotonicity of `invPressureDensityMap π` on `(0, ∞)` when `π` is strictly monotone and
bijective on `(0, ∞)`. -/
theorem strictMonoOn_invPressureDensityMap {π : ℝ → ℝ}
    (hmono : StrictMonoOn π (Set.Ioi 0)) (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0)) :
    StrictMonoOn (invPressureDensityMap π) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hρ₁ : invPressureDensityMap π p₁ ∈ Set.Ioi (0 : ℝ) := invPressureDensityMap_pos hbij hp₁
  have hρ₂ : invPressureDensityMap π p₂ ∈ Set.Ioi (0 : ℝ) := invPressureDensityMap_pos hbij hp₂
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · have hpeq : π (invPressureDensityMap π p₁) = π (invPressureDensityMap π p₂) :=
      congrArg π heq.symm
    rw [apply_invPressureDensityMap hbij hp₁, apply_invPressureDensityMap hbij hp₂] at hpeq
    exact hp₁₂.ne hpeq
  · have hplt : π (invPressureDensityMap π p₂) < π (invPressureDensityMap π p₁) :=
      hmono hρ₂ hρ₁ hlt
    rw [apply_invPressureDensityMap hbij hp₁, apply_invPressureDensityMap hbij hp₂] at hplt
    exact not_lt_of_gt hp₁₂ hplt

/-- Continuity of `invPressureDensityMap π` on `(0, ∞)` when `π` is continuous, strictly monotone,
and bijective on `(0, ∞)`. -/
theorem continuousOn_invPressureDensityMap {π : ℝ → ℝ}
    (hcont : ContinuousOn π (Set.Ioi 0)) (hmono : StrictMonoOn π (Set.Ioi 0))
    (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0)) :
    ContinuousOn (invPressureDensityMap π) (Set.Ioi 0) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ρ₀ : ℝ := invPressureDensityMap π p
  have hρ₀ : 0 < ρ₀ := invPressureDensityMap_pos hbij hp
  let δρ : ℝ := min ε (ρ₀ / 2)
  have hδρ_pos : 0 < δρ := lt_min hε (half_pos hρ₀)
  have hδρ_le_ε : δρ ≤ ε := min_le_left ε (ρ₀ / 2)
  have hρ_lo : 0 < ρ₀ - δρ := by
    have hle : δρ ≤ ρ₀ / 2 := min_le_right ε (ρ₀ / 2)
    linarith
  have hle_interval : ρ₀ - δρ ≤ ρ₀ + δρ := by linarith
  have hsub_Icc : Set.Icc (ρ₀ - δρ) (ρ₀ + δρ) ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hρ_lo hx.1
  have himg : π '' Set.Ioo (ρ₀ - δρ) (ρ₀ + δρ) = Set.Ioo (π (ρ₀ - δρ)) (π (ρ₀ + δρ)) :=
    (hcont.mono hsub_Icc).image_Ioo_of_strictMonoOn hle_interval (hmono.mono hsub_Icc)
  have hρ₀_in : ρ₀ ∈ Set.Ioo (ρ₀ - δρ) (ρ₀ + δρ) := ⟨by linarith, by linarith⟩
  have hp_in_img : p ∈ Set.Ioo (π (ρ₀ - δρ)) (π (ρ₀ + δρ)) := by
    have hmem : π ρ₀ ∈ π '' Set.Ioo (ρ₀ - δρ) (ρ₀ + δρ) := ⟨ρ₀, hρ₀_in, rfl⟩
    rwa [himg, apply_invPressureDensityMap hbij hp] at hmem
  let η : ℝ := min (p - π (ρ₀ - δρ)) (π (ρ₀ + δρ) - p)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hp_in_img.1) (sub_pos.mpr hp_in_img.2)
  refine ⟨η, hη_pos, fun q hq ↦ ?_⟩
  rw [Real.dist_eq] at hq ⊢
  have hq_abs := abs_lt.mp hq
  have hη₁ : η ≤ p - π (ρ₀ - δρ) := min_le_left _ _
  have hη₂ : η ≤ π (ρ₀ + δρ) - p := min_le_right _ _
  have hq_mem : q ∈ Set.Ioo (π (ρ₀ - δρ)) (π (ρ₀ + δρ)) := ⟨by linarith, by linarith⟩
  rw [← himg] at hq_mem
  rcases hq_mem with ⟨ρ, hρ_mem, rfl⟩
  have hρ_pos : 0 < ρ := lt_trans hρ_lo hρ_mem.1
  rw [invPressureDensityMap_apply hbij hρ_pos]
  exact abs_lt.mpr ⟨by linarith [hρ_mem.1], by linarith [hρ_mem.2]⟩

/-- Large-pressure limit `lim_{p → ∞} π⁻¹(p) = ∞` for any strictly monotone bijection `π` of
`(0, ∞)`. -/
theorem tendsto_invPressureDensityMap_atTop {π : ℝ → ℝ}
    (hmono : StrictMonoOn π (Set.Ioi 0)) (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0)) :
    Filter.Tendsto (invPressureDensityMap π) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let ρ₀ : ℝ := max b 1
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hπ_pos : 0 < π ρ₀ := hbij.mapsTo hρ₀_pos
  refine ⟨π ρ₀, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le hπ_pos hp
  have hb_le : b ≤ ρ₀ := le_max_left b 1
  have hmono_inv := (strictMonoOn_invPressureDensityMap hmono hbij).monotoneOn hπ_pos hp_pos hp
  rw [invPressureDensityMap_apply hbij hρ₀_pos] at hmono_inv
  exact hb_le.trans hmono_inv

/-- Small-pressure limit `lim_{p → 0⁺} π⁻¹(p) = 0` for any strictly monotone bijection `π` of
`(0, ∞)`. -/
theorem tendsto_invPressureDensityMap_nhdsGT_zero {π : ℝ → ℝ}
    (hmono : StrictMonoOn π (Set.Ioi 0)) (hbij : Set.BijOn π (Set.Ioi 0) (Set.Ioi 0)) :
    Filter.Tendsto (invPressureDensityMap π) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hπ_pos : 0 < π (ε / 2) := hbij.mapsTo hε2_pos
  filter_upwards [Ioo_mem_nhdsGT hπ_pos] with p hp
  have hp_pos : 0 < p := hp.1
  have hinv_pos : 0 < invPressureDensityMap π p := invPressureDensityMap_pos hbij hp_pos
  have hinv_lt : invPressureDensityMap π p < ε / 2 := by
    have hlt := strictMonoOn_invPressureDensityMap hmono hbij hp_pos hπ_pos hp.2
    rwa [invPressureDensityMap_apply hbij hε2_pos] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  linarith

/-- Implicit mixture volume-fraction sum `∑ α, d α / πInv α p` evaluated at candidate common
pressure `p`. -/
noncomputable def implicitMixtureVolumeSum {n : ℕ} (πInv : Fin n → ℝ → ℝ) (d : Fin n → ℝ)
    (p : ℝ) : ℝ :=
  ∑ α, d α / πInv α p

lemma implicitMixtureVolumeSum_def {n : ℕ} (πInv : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (p : ℝ) :
    implicitMixtureVolumeSum πInv d p = ∑ α, d α / πInv α p := by
  rfl

@[simp]
lemma implicitMixtureVolumeSum_zero_density {n : ℕ} (πInv : Fin n → ℝ → ℝ) (p : ℝ) :
    implicitMixtureVolumeSum πInv 0 p = 0 := by
  simp [implicitMixtureVolumeSum]

/-- Under equal constituent pressures (`ρ α = πInv α p`), the constituent volumetric fractions sum
to `1` if and only if `implicitMixtureVolumeSum πInv d p = 1`. -/
theorem sum_volumetricFraction_eq_one_iff_implicitMixtureEOS {n : ℕ}
    {πInv : Fin n → ℝ → ℝ} {d ρ : Fin n → ℝ} {p : ℝ}
    (hρ : ∀ α, ρ α = πInv α p) :
    ∑ α, volumetricFraction d ρ α = 1 ↔ implicitMixtureVolumeSum πInv d p = 1 := by
  simp [volumetricFraction, implicitMixtureVolumeSum, hρ]

/-- Direct algebraic rewrite of the volumetric-fraction sum under equal constituent pressures
`ρ α = πInv α p`. -/
lemma sum_volumetricFraction_eq_implicitMixtureVolumeSum {n : ℕ}
    {πInv : Fin n → ℝ → ℝ} (d : Fin n → ℝ) {ρ : Fin n → ℝ} {p : ℝ}
    (hρ : ∀ α, ρ α = πInv α p) :
    ∑ α, volumetricFraction d ρ α = implicitMixtureVolumeSum πInv d p := by
  simp [volumetricFraction, implicitMixtureVolumeSum, hρ]

/-- Strict antitonicity of the implicit mixture volume sum `p ↦ ∑ α, d α / π_α⁻¹(p)` on `(0, ∞)`
when all partial densities are nonnegative, total density is positive, and each `π α` is a strictly
monotone bijection of `(0, ∞)`. -/
theorem strictAntiOn_implicitMixtureVolumeSum {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d) {π : Fin n → ℝ → ℝ}
    (hmono : ∀ α, StrictMonoOn (π α) (Set.Ioi 0))
    (hbij : ∀ α, Set.BijOn (π α) (Set.Ioi 0) (Set.Ioi 0)) :
    StrictAntiOn (implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d)
      (Set.Ioi 0) := by
  obtain ⟨α₀, hα₀⟩ := exists_pos_of_totalDensity_pos hd_pos
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  simp only [implicitMixtureVolumeSum]
  apply Finset.sum_lt_sum
  · intro α _
    have hρ₁_pos : 0 < invPressureDensityMap (π α) p₁ := invPressureDensityMap_pos (hbij α) hp₁
    have hρ₁₂ : invPressureDensityMap (π α) p₁ ≤ invPressureDensityMap (π α) p₂ :=
      (strictMonoOn_invPressureDensityMap (hmono α) (hbij α) hp₁ hp₂ hp₁₂).le
    exact div_le_div_of_nonneg_left (hd α) hρ₁_pos hρ₁₂
  · refine ⟨α₀, Finset.mem_univ α₀, ?_⟩
    have hρ₁_pos : 0 < invPressureDensityMap (π α₀) p₁ := invPressureDensityMap_pos (hbij α₀) hp₁
    have hρ₁₂ : invPressureDensityMap (π α₀) p₁ < invPressureDensityMap (π α₀) p₂ :=
      strictMonoOn_invPressureDensityMap (hmono α₀) (hbij α₀) hp₁ hp₂ hp₁₂
    exact div_lt_div_of_pos_left hα₀ hρ₁_pos hρ₁₂

/-- Continuity of the implicit mixture volume sum on `(0, ∞)`. -/
theorem continuousOn_implicitMixtureVolumeSum {n : ℕ} (d : Fin n → ℝ) {π : Fin n → ℝ → ℝ}
    (hcont : ∀ α, ContinuousOn (π α) (Set.Ioi 0))
    (hmono : ∀ α, StrictMonoOn (π α) (Set.Ioi 0))
    (hbij : ∀ α, Set.BijOn (π α) (Set.Ioi 0) (Set.Ioi 0)) :
    ContinuousOn (implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d)
      (Set.Ioi 0) := by
  unfold implicitMixtureVolumeSum
  refine continuousOn_finsetSum Finset.univ fun α _ ↦ ?_
  refine continuousOn_const.div
    (continuousOn_invPressureDensityMap (hcont α) (hmono α) (hbij α)) ?_
  intro p hp
  exact (invPressureDensityMap_pos (hbij α) hp).ne'

/-- Large-pressure asymptotic limit `lim_{p → ∞} ∑ α, d α / π_α⁻¹(p) = 0`. -/
theorem tendsto_implicitMixtureVolumeSum_atTop {n : ℕ} (d : Fin n → ℝ) {π : Fin n → ℝ → ℝ}
    (hmono : ∀ α, StrictMonoOn (π α) (Set.Ioi 0))
    (hbij : ∀ α, Set.BijOn (π α) (Set.Ioi 0) (Set.Ioi 0)) :
    Filter.Tendsto (implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d)
      Filter.atTop (𝓝 0) := by
  unfold implicitMixtureVolumeSum
  have hsum : (0 : ℝ) = ∑ _α : Fin n, (0 : ℝ) := by simp
  rw [hsum]
  refine tendsto_finsetSum Finset.univ fun α _ ↦ ?_
  have hinv : Filter.Tendsto (fun p ↦ (invPressureDensityMap (π α) p)⁻¹) Filter.atTop (𝓝 0) :=
    (tendsto_invPressureDensityMap_atTop (hmono α) (hbij α)).inv_tendsto_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

/-- Small-pressure asymptotic limit `lim_{p → 0⁺} ∑ α, d α / π_α⁻¹(p) = ∞` when partial densities
are nonnegative and total density is strictly positive. -/
theorem tendsto_implicitMixtureVolumeSum_nhdsGT_zero {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d) {π : Fin n → ℝ → ℝ}
    (hmono : ∀ α, StrictMonoOn (π α) (Set.Ioi 0))
    (hbij : ∀ α, Set.BijOn (π α) (Set.Ioi 0) (Set.Ioi 0)) :
    Filter.Tendsto (implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d)
      (𝓝[>] 0) Filter.atTop := by
  obtain ⟨α₀, hα₀⟩ := exists_pos_of_totalDensity_pos hd_pos
  have hnhds : Filter.Tendsto (invPressureDensityMap (π α₀)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_invPressureDensityMap_nhdsGT_zero (hmono α₀) (hbij α₀),
        Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          Set.mem_Ioi.mpr (invPressureDensityMap_pos (hbij α₀) hp)⟩
  have hterm : Filter.Tendsto (fun p ↦ d α₀ / invPressureDensityMap (π α₀) p)
      (𝓝[>] 0) Filter.atTop := by
    have hinv := hnhds.inv_tendsto_nhdsGT_zero
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hα₀ hinv
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hterm
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp only [implicitMixtureVolumeSum]
  exact Finset.single_le_sum
    (f := fun α ↦ d α / invPressureDensityMap (π α) p)
    (fun α _ ↦ div_nonneg (hd α) (invPressureDensityMap_pos (hbij α) hp).le)
    (Finset.mem_univ α₀)

/-- Existence and uniqueness of positive mixture pressure solving the implicit equation of state
`∑ α, d α / π_α⁻¹(p) = 1` on `(0, ∞)` when partial densities are nonnegative with positive total
density and each constituent pressure-density map `π α` is continuous, strictly increasing, and
bijective on `(0, ∞)`. -/
theorem existsUnique_implicitMixturePressure {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d) {π : Fin n → ℝ → ℝ}
    (hcont : ∀ α, ContinuousOn (π α) (Set.Ioi 0))
    (hmono : ∀ α, StrictMonoOn (π α) (Set.Ioi 0))
    (hbij : ∀ α, Set.BijOn (π α) (Set.Ioi 0) (Set.Ioi 0)) :
    ∃! p : ℝ, 0 < p ∧
      implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d p = 1 := by
  let F : ℝ → ℝ := implicitMixtureVolumeSum (fun α ↦ invPressureDensityMap (π α)) d
  have hF_anti : StrictAntiOn F (Set.Ioi 0) :=
    strictAntiOn_implicitMixtureVolumeSum hd hd_pos hmono hbij
  have hF_cont : ContinuousOn F (Set.Ioi 0) :=
    continuousOn_implicitMixtureVolumeSum d hcont hmono hbij
  have hF_top : Filter.Tendsto F Filter.atTop (𝓝 0) :=
    tendsto_implicitMixtureVolumeSum_atTop d hmono hbij
  have hF_zero : Filter.Tendsto F (𝓝[>] 0) Filter.atTop :=
    tendsto_implicitMixtureVolumeSum_nhdsGT_zero hd hd_pos hmono hbij
  have h_small : ∃ p₁ > 0, 1 ≤ F p₁ := by
    have hev := hF_zero.eventually (Filter.eventually_ge_atTop (1 : ℝ))
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨p₁, hp₁F, hp₁_pos⟩
    exact ⟨p₁, hp₁_pos, hp₁F⟩
  obtain ⟨p₁, hp₁_pos, hp₁F⟩ := h_small
  have h_large : ∃ p₂, p₁ ≤ p₂ ∧ F p₂ ≤ 1 := by
    have hev_lt : ∀ᶠ p in Filter.atTop, F p < 1 :=
      hF_top.eventually (Iio_mem_nhds zero_lt_one)
    have hev_ge : ∀ᶠ p in Filter.atTop, p₁ ≤ p := Filter.eventually_ge_atTop p₁
    rcases (hev_lt.and hev_ge).exists with ⟨p₂, hp₂F, hp₁₂⟩
    exact ⟨p₂, hp₁₂, hp₂F.le⟩
  obtain ⟨p₂, hp₁₂, hp₂F⟩ := h_large
  have hsub : Set.Icc p₁ p₂ ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hp₁_pos hx.1
  have hmed : (1 : ℝ) ∈ Set.Icc (F p₂) (F p₁) := ⟨hp₂F, hp₁F⟩
  rcases intermediate_value_Icc' hp₁₂ (hF_cont.mono hsub) hmed with ⟨p, hp_mem, hp_eq⟩
  refine ⟨p, ⟨hsub hp_mem, hp_eq⟩, ?_⟩
  rintro q ⟨hq_pos, hq_eq⟩
  exact hF_anti.injOn hq_pos (hsub hp_mem) (hq_eq.trans hp_eq.symm)

end ImplicitMixtureEOS

/-! ### Linear Compressibility and Explicit Mixture Pressure -/

section LinearCompressibilityEOS

/-- Linear approximation `Z(p) = 1 + a * p` of a gas constituent compressibility factor as a
function of pressure `p` with temperature-dependent slope parameter `a`. -/
def linearCompressibility (a p : ℝ) : ℝ :=
  1 + a * p

lemma linearCompressibility_def (a p : ℝ) :
    linearCompressibility a p = 1 + a * p := by
  rfl

@[simp]
lemma linearCompressibility_zero_left (p : ℝ) :
    linearCompressibility 0 p = 1 := by
  simp [linearCompressibility]

@[simp]
lemma linearCompressibility_zero_right (a : ℝ) :
    linearCompressibility a 0 = 1 := by
  simp [linearCompressibility]

/-- Constituent density-pressure state relation `ρ = p / (R * T * Z)` for specific gas constant
`R`, absolute temperature `T`, compressibility factor `Z`, and pressure `p`. -/
noncomputable def individualDensityEOS (R T Z p : ℝ) : ℝ :=
  p / (R * T * Z)

lemma individualDensityEOS_def (R T Z p : ℝ) :
    individualDensityEOS R T Z p = p / (R * T * Z) := by
  rfl

@[simp]
lemma individualDensityEOS_zero_pressure (R T Z : ℝ) :
    individualDensityEOS R T Z 0 = 0 := by
  simp [individualDensityEOS]

@[simp]
lemma individualDensityEOS_one_compressibility (R T p : ℝ) :
    individualDensityEOS R T 1 p = p / (R * T) := by
  simp [individualDensityEOS]

/-- Nonvanishing of `individualDensityEOS R T Z p` when `p ≠ 0`, `R ≠ 0`, `T ≠ 0`, and `Z ≠ 0`. -/
lemma individualDensityEOS_ne_zero {R T Z p : ℝ}
    (hp : p ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) (hZ : Z ≠ 0) :
    individualDensityEOS R T Z p ≠ 0 :=
  div_ne_zero hp (mul_ne_zero (mul_ne_zero hR hT) hZ)

/-- Explicit ideal-gas mixture pressure `p(d) = ∑ α, d α * R α * T` corresponding to unit
compressibility (`a α = 0` for all constituents). -/
def idealMixturePressure {n : ℕ} (R : Fin n → ℝ) (T : ℝ) (d : Fin n → ℝ) : ℝ :=
  ∑ α, d α * R α * T

lemma idealMixturePressure_def {n : ℕ} (R : Fin n → ℝ) (T : ℝ) (d : Fin n → ℝ) :
    idealMixturePressure R T d = ∑ α, d α * R α * T := by
  rfl

@[simp]
lemma idealMixturePressure_zero_density {n : ℕ} (R : Fin n → ℝ) (T : ℝ) :
    idealMixturePressure R T 0 = 0 := by
  simp [idealMixturePressure]

/-- Strict positivity of the ideal-gas mixture pressure when partial densities are nonnegative with
positive total density, all specific gas constants are positive, and absolute temperature is
positive. -/
lemma idealMixturePressure_pos {n : ℕ} {R : Fin n → ℝ} {T : ℝ} {d : Fin n → ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d)
    (hR : ∀ α, 0 < R α) (hT : 0 < T) :
    0 < idealMixturePressure R T d := by
  obtain ⟨α₀, hα₀⟩ := exists_pos_of_totalDensity_pos hd_pos
  unfold idealMixturePressure
  refine Finset.sum_pos' (fun α _ ↦ ?_) ⟨α₀, Finset.mem_univ α₀, ?_⟩
  · exact mul_nonneg (mul_nonneg (hd α) (hR α).le) hT.le
  · exact mul_pos (mul_pos hα₀ (hR α₀)) hT

/-- Explicit mixture pressure `p(d) = (∑ α, d α * R α * T) / (1 - ∑ α, d α * R α * T * a α)`
for an `n`-component gas mixture with linear compressibility slopes `a : Fin n → ℝ`. -/
noncomputable def linearMixturePressure {n : ℕ} (R a : Fin n → ℝ) (T : ℝ)
    (d : Fin n → ℝ) : ℝ :=
  (∑ α, d α * R α * T) / (1 - ∑ α, d α * R α * T * a α)

lemma linearMixturePressure_def {n : ℕ} (R a : Fin n → ℝ) (T : ℝ) (d : Fin n → ℝ) :
    linearMixturePressure R a T d =
      (∑ α, d α * R α * T) / (1 - ∑ α, d α * R α * T * a α) := by
  rfl

@[simp]
lemma linearMixturePressure_zero_density {n : ℕ} (R a : Fin n → ℝ) (T : ℝ) :
    linearMixturePressure R a T 0 = 0 := by
  simp [linearMixturePressure]

/-- When all compressibility slopes vanish (`a = 0`), the explicit linear-compressibility mixture
pressure reduces to the ideal mixture pressure `∑ α, d α * R α * T`. -/
@[simp]
lemma linearMixturePressure_zero_slope {n : ℕ} (R : Fin n → ℝ) (T : ℝ) (d : Fin n → ℝ) :
    linearMixturePressure R 0 T d = idealMixturePressure R T d := by
  simp [linearMixturePressure, idealMixturePressure]

/-- Equivalence between the implicit mixture equation of state under linear compressibility
`∑ α, d α / individualDensityEOS (R α) T (linearCompressibility (a α) p) p = 1` and the explicit
closed-form pressure `p = linearMixturePressure R a T d`, for `p ≠ 0`, `R α ≠ 0`, `T ≠ 0`,
`linearCompressibility (a α) p ≠ 0`, and nonvanishing denominator
`1 - ∑ α, d α * R α * T * a α ≠ 0`. -/
theorem linearCompressibilityEOS_iff_eq_linearMixturePressure {n : ℕ}
    {R a d : Fin n → ℝ} {T p : ℝ} (hp : p ≠ 0)
    (hR : ∀ α, R α ≠ 0) (hT : T ≠ 0)
    (hZ : ∀ α, linearCompressibility (a α) p ≠ 0)
    (hden : 1 - ∑ α, d α * R α * T * a α ≠ 0) :
    ∑ α, d α / individualDensityEOS (R α) T (linearCompressibility (a α) p) p = 1 ↔
      p = linearMixturePressure R a T d := by
  have hsum :
      ∑ α, d α / individualDensityEOS (R α) T (linearCompressibility (a α) p) p =
        ((∑ α, d α * R α * T) + p * ∑ α, d α * R α * T * a α) / p := by
    calc
      ∑ α, d α / individualDensityEOS (R α) T (linearCompressibility (a α) p) p =
          ∑ α, (d α * R α * T + p * (d α * R α * T * a α)) / p := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hRTZ : R α * T * linearCompressibility (a α) p ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hR α) hT) (hZ α)
        have hρ_ne : individualDensityEOS (R α) T (linearCompressibility (a α) p) p ≠ 0 :=
          div_ne_zero hp hRTZ
        rw [div_eq_div_iff hρ_ne hp, individualDensityEOS]
        calc
          d α * p = d α * p * (R α * T * linearCompressibility (a α) p) /
              (R α * T * linearCompressibility (a α) p) :=
            (mul_div_cancel_right₀ _ hRTZ).symm
          _ = (d α * R α * T + p * (d α * R α * T * a α)) *
              (p / (R α * T * linearCompressibility (a α) p)) := by
            rw [mul_div_assoc', linearCompressibility]
            congr 1
            ring
      _ = ((∑ α, d α * R α * T) + p * ∑ α, d α * R α * T * a α) / p := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, div_eq_iff hp, one_mul, linearMixturePressure, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Strict positivity of `linearMixturePressure R a T d` when partial densities are nonnegative
with positive total density, `0 < R α`, `0 < T`, and `∑ α, d α * R α * T * a α < 1`. -/
theorem linearMixturePressure_pos {n : ℕ} {R a d : Fin n → ℝ} {T : ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d)
    (hR : ∀ α, 0 < R α) (hT : 0 < T)
    (hsub : ∑ α, d α * R α * T * a α < 1) :
    0 < linearMixturePressure R a T d := by
  rw [linearMixturePressure]
  exact div_pos (idealMixturePressure_pos hd hd_pos hR hT) (sub_pos.mpr hsub)

/-- Variable wave-speed derivative of `linearMixturePressure` with respect to total mixture density
`ρ` at fixed mass-fraction composition `c : Fin n → ℝ` (where `d = fun α ↦ ρ * c α`):
`∂p/∂ρ = (∑ α, c α * R α * T) / (1 - ρ * ∑ α, c α * R α * T * a α) ^ 2`. -/
theorem hasDerivAt_linearMixturePressure_density {n : ℕ} (R a c : Fin n → ℝ) (T ρ : ℝ)
    (hden : 1 - ρ * ∑ α, c α * R α * T * a α ≠ 0) :
    HasDerivAt (fun r ↦ linearMixturePressure R a T (fun α ↦ r * c α))
      ((∑ α, c α * R α * T) / (1 - ρ * ∑ α, c α * R α * T * a α) ^ 2) ρ := by
  let A : ℝ := ∑ α, c α * R α * T
  let B : ℝ := ∑ α, c α * R α * T * a α
  have hfun : (fun r ↦ linearMixturePressure R a T (fun α ↦ r * c α)) =
      fun r ↦ (r * A) / (1 - r * B) := by
    ext r
    simp only [linearMixturePressure, A, B, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ by ring
    · congr 1
      refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hfun]
  have hnum : HasDerivAt (fun r ↦ r * A) (1 * A) ρ := (hasDerivAt_id ρ).mul_const A
  have hmulB : HasDerivAt (fun r ↦ r * B) (1 * B) ρ := (hasDerivAt_id ρ).mul_const B
  have hsub_deriv : HasDerivAt (fun r ↦ 1 - r * B) (0 - 1 * B) ρ :=
    (hasDerivAt_const ρ (1 : ℝ)).sub hmulB
  have hquot := hnum.div hsub_deriv hden
  convert hquot using 1
  ring

/-- In the ideal-gas limit (`a = 0`), the density derivative of mixture pressure at fixed
composition `c` reduces to the constant squared wave speed `∑ α, c α * R α * T`. -/
lemma hasDerivAt_idealMixturePressure_density {n : ℕ} (R c : Fin n → ℝ) (T ρ : ℝ) :
    HasDerivAt (fun r ↦ linearMixturePressure R 0 T (fun α ↦ r * c α))
      (∑ α, c α * R α * T) ρ := by
  have h := hasDerivAt_linearMixturePressure_density R 0 c T ρ (by simp)
  simpa using h

/-- Strict positivity of the variable squared sound speed
`deriv (fun r ↦ linearMixturePressure R a T (fun α ↦ r * c α)) ρ` when
`0 < ∑ α, c α * R α * T` and `1 - ρ * ∑ α, c α * R α * T * a α ≠ 0`. -/
lemma deriv_linearMixturePressure_density_pos {n : ℕ} {R a c : Fin n → ℝ} {T ρ : ℝ}
    (hcRT : 0 < ∑ α, c α * R α * T)
    (hden : 1 - ρ * ∑ α, c α * R α * T * a α ≠ 0) :
    0 < deriv (fun r ↦ linearMixturePressure R a T (fun α ↦ r * c α)) ρ := by
  rw [(hasDerivAt_linearMixturePressure_density R a c T ρ hden).deriv]
  exact div_pos hcRT (sq_pos_of_ne_zero hden)

private lemma continuousOn_idealPressureMap (R T : ℝ) :
    ContinuousOn (fun ρ ↦ R * T * ρ) (Set.Ioi 0) :=
  (continuous_const.mul continuous_id).continuousOn

private lemma strictMonoOn_idealPressureMap {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    StrictMonoOn (fun ρ ↦ R * T * ρ) (Set.Ioi 0) := by
  intro ρ₁ _ ρ₂ _ h₁₂
  exact mul_lt_mul_of_pos_left h₁₂ (mul_pos hR hT)

private lemma bijOn_idealPressureMap {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Set.BijOn (fun ρ ↦ R * T * ρ) (Set.Ioi 0) (Set.Ioi 0) := by
  have hRT : 0 < R * T := mul_pos hR hT
  refine ⟨fun ρ hρ ↦ mul_pos hRT hρ, (strictMonoOn_idealPressureMap hR hT).injOn, ?_⟩
  intro p hp
  refine ⟨p / (R * T), div_pos hp hRT, ?_⟩
  exact mul_div_cancel₀ p hRT.ne'

/-- Evaluation of `invPressureDensityMap` on the ideal-gas map `ρ ↦ R * T * ρ` for `0 < p`. -/
lemma invPressureDensityMap_idealPressureMap {R T p : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hp : 0 < p) :
    invPressureDensityMap (fun ρ ↦ R * T * ρ) p = p / (R * T) := by
  have hRT : 0 < R * T := mul_pos hR hT
  have hbij := bijOn_idealPressureMap hR hT
  have hpos : 0 < p / (R * T) := div_pos hp hRT
  calc
    invPressureDensityMap (fun ρ ↦ R * T * ρ) p =
        invPressureDensityMap (fun ρ ↦ R * T * ρ) (R * T * (p / (R * T))) := by
      rw [mul_div_cancel₀ p hRT.ne']
    _ = p / (R * T) := invPressureDensityMap_apply hbij hpos

/-- Instantiation of `existsUnique_implicitMixturePressure` on the constituent ideal-gas mappings
`π α ρ = R α * T * ρ`, confirming joint hypothesis satisfiability on genuine multi-gas mixtures. -/
theorem existsUnique_idealMixturePressure {n : ℕ} {R d : Fin n → ℝ} {T : ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d)
    (hR : ∀ α, 0 < R α) (hT : 0 < T) :
    ∃! p : ℝ, 0 < p ∧
      implicitMixtureVolumeSum
        (fun α ↦ invPressureDensityMap (fun ρ ↦ R α * T * ρ)) d p = 1 :=
  existsUnique_implicitMixturePressure hd hd_pos
    (fun α ↦ continuousOn_idealPressureMap (R α) T)
    (fun α ↦ strictMonoOn_idealPressureMap (hR α) hT)
    (fun α ↦ bijOn_idealPressureMap (hR α) hT)

/-- The unique positive pressure solving the implicit mixture equation of state for constituent
ideal gases `π α ρ = R α * T * ρ` equals `idealMixturePressure R T d`. -/
theorem idealMixturePressure_unique_eq {n : ℕ} {R d : Fin n → ℝ} {T : ℝ}
    (hd : ∀ α, 0 ≤ d α) (hd_pos : 0 < totalDensity d)
    (hR : ∀ α, 0 < R α) (hT : 0 < T) :
    0 < idealMixturePressure R T d ∧
      implicitMixtureVolumeSum
        (fun α ↦ invPressureDensityMap (fun ρ ↦ R α * T * ρ)) d
        (idealMixturePressure R T d) = 1 := by
  have hp_pos : 0 < idealMixturePressure R T d := idealMixturePressure_pos hd hd_pos hR hT
  refine ⟨hp_pos, ?_⟩
  unfold implicitMixtureVolumeSum
  have hcongr :
      ∑ α, d α / invPressureDensityMap (fun ρ ↦ R α * T * ρ) (idealMixturePressure R T d) =
        ∑ α, (d α * R α * T) / idealMixturePressure R T d := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [invPressureDensityMap_idealPressureMap (hR α) hT hp_pos, div_div_eq_mul_div]
    ring
  rw [hcongr, ← Finset.sum_div, ← idealMixturePressure_def]
  exact div_self hp_pos.ne'

end LinearCompressibilityEOS

/-! ### Single-Pipe 1D Isothermal Euler and Multi-Component PDE Conservation Systems -/

section SinglePipePDEs

/-- Isothermal homogeneous gas wave (sound) speed `σ = √(Z * R * T)`. -/
noncomputable def homogeneousWaveSpeed (Z R T : ℝ) : ℝ :=
  Real.sqrt (Z * R * T)

lemma homogeneousWaveSpeed_def (Z R T : ℝ) :
    homogeneousWaveSpeed Z R T = Real.sqrt (Z * R * T) := by
  rfl

/-- Squared isothermal wave speed `σ ^ 2 = Z * R * T` whenever `0 ≤ Z * R * T`. -/
@[simp]
lemma sq_homogeneousWaveSpeed {Z R T : ℝ} (hZRT : 0 ≤ Z * R * T) :
    homogeneousWaveSpeed Z R T ^ 2 = Z * R * T :=
  Real.sq_sqrt hZRT

/-- Pointwise 1D isothermal homogeneous-gas Euler equations at `(t, x)` with Darcy-Weisbach
turbulent friction parameter `λ`, pipe diameter `D`, gravitational acceleration `g`, elevation
profile `h : ℝ → ℝ`, compressibility factor `Z : ℝ → ℝ → ℝ`, specific gas constant `R`, and
temperature `T`:
* mass conservation: `∂_t d + ∂_x (d v) = 0`;
* momentum conservation: `∂_t (d v) + ∂_x (d v^2 + p) = -(λ / (2 D)) d v |v| - d g ∂_x h`;
* equation of state: `p = Z(p, T) R T d`. -/
def SatisfiesHomogeneousEulerPDE (lam D g R T : ℝ) (Z : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (d v p : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s ↦ d s x) t + deriv (fun y ↦ d t y * v t y) x = 0 ∧
    deriv (fun s ↦ d s x * v s x) t +
        deriv (fun y ↦ d t y * v t y ^ 2 + p t y) x =
      -(lam / (2 * D)) * d t x * v t x * |v t x| - d t x * g * deriv h x ∧
    p t x = Z (p t x) T * R * T * d t x

lemma satisfiesHomogeneousEulerPDE_def (lam D g R T : ℝ) (Z : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (d v p : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesHomogeneousEulerPDE lam D g R T Z h d v p t x ↔
      deriv (fun s ↦ d s x) t + deriv (fun y ↦ d t y * v t y) x = 0 ∧
        deriv (fun s ↦ d s x * v s x) t +
            deriv (fun y ↦ d t y * v t y ^ 2 + p t y) x =
          -(lam / (2 * D)) * d t x * v t x * |v t x| - d t x * g * deriv h x ∧
        p t x = Z (p t x) T * R * T * d t x := by
  rfl

/-- Under `SatisfiesHomogeneousEulerPDE` and `0 ≤ Z(p(t, x), T) * R * T`, the pressure state law
equals `σ ^ 2 * d(t, x)` where `σ = homogeneousWaveSpeed (Z (p t x) T) R T`. -/
lemma stateLaw_eq_sq_waveSpeed_mul_density {lam D g R T : ℝ} {Z : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {d v p : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpde : SatisfiesHomogeneousEulerPDE lam D g R T Z h d v p t x)
    (hZRT : 0 ≤ Z (p t x) T * R * T) :
    p t x = homogeneousWaveSpeed (Z (p t x) T) R T ^ 2 * d t x := by
  rw [sq_homogeneousWaveSpeed hZRT]
  exact hpde.2.2

/-- Horizontal-pipe specialization of the 1D isothermal homogeneous-gas Euler equations (omitting
the gravitational slope term when `∂_x h = 0`). -/
def SatisfiesHomogeneousHorizontalEulerPDE (lam D R T : ℝ) (Z : ℝ → ℝ → ℝ)
    (d v p : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s ↦ d s x) t + deriv (fun y ↦ d t y * v t y) x = 0 ∧
    deriv (fun s ↦ d s x * v s x) t +
        deriv (fun y ↦ d t y * v t y ^ 2 + p t y) x =
      -(lam / (2 * D)) * d t x * v t x * |v t x| ∧
    p t x = Z (p t x) T * R * T * d t x

/-- When the pipe elevation has zero spatial slope (`deriv h x = 0`), the full 1D Euler system
reduces to `SatisfiesHomogeneousHorizontalEulerPDE`. -/
theorem satisfiesHomogeneousEulerPDE_iff_horizontal_of_deriv_zero
    {lam D g R T : ℝ} {Z : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {d v p : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh : deriv h x = 0) :
    SatisfiesHomogeneousEulerPDE lam D g R T Z h d v p t x ↔
      SatisfiesHomogeneousHorizontalEulerPDE lam D R T Z d v p t x := by
  simp [SatisfiesHomogeneousEulerPDE, SatisfiesHomogeneousHorizontalEulerPDE, hh]

/-- Pointwise multi-component advection-diffusion and momentum PDE system at `(t, x)` on a
horizontal pipe with constituent diffusion coefficients `ε : Fin n → ℝ`:
* species conservation: `∀ α, ∂_t (d α) + ∂_x (d α * v) = ε α * ∂_xx (d α)`;
* mixture momentum conservation:
  `∂_t (dTot * v) + ∂_x (dTot * v^2 + p) = -(λ / (2 D)) * dTot * v * |v|`,
  where `dTot(t, x) = totalDensity (fun α ↦ d α t x)`. -/
def SatisfiesMixtureAdvectionDiffusionPDE {n : ℕ} (lam D : ℝ) (ε : Fin n → ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (v p : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ α, deriv (fun s ↦ d α s x) t + deriv (fun y ↦ d α t y * v t y) x =
      ε α * deriv (deriv (fun y ↦ d α t y)) x) ∧
    deriv (fun s ↦ totalDensity (fun α ↦ d α s x) * v s x) t +
        deriv (fun y ↦ totalDensity (fun α ↦ d α t y) * v t y ^ 2 + p t y) x =
      -(lam / (2 * D)) * totalDensity (fun α ↦ d α t x) * v t x * |v t x|

lemma satisfiesMixtureAdvectionDiffusionPDE_def {n : ℕ} (lam D : ℝ) (ε : Fin n → ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (v p : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesMixtureAdvectionDiffusionPDE lam D ε d v p t x ↔
      (∀ α, deriv (fun s ↦ d α s x) t + deriv (fun y ↦ d α t y * v t y) x =
          ε α * deriv (deriv (fun y ↦ d α t y)) x) ∧
        deriv (fun s ↦ totalDensity (fun α ↦ d α s x) * v s x) t +
            deriv (fun y ↦ totalDensity (fun α ↦ d α t y) * v t y ^ 2 + p t y) x =
          -(lam / (2 * D)) * totalDensity (fun α ↦ d α t x) * v t x * |v t x| := by
  rfl

/-- Pointwise simplified multi-component conservation system at `(t, x)` formulated in terms of
constituent mass fractions `c α = massFraction (fun β ↦ d β t x) α` and per-area total mass flux
`φ`:
* species mass conservation: `∀ α, ∂_t (d α) + ∂_x (c α * φ) = 0`;
* mixture momentum conservation: `∂_t φ + ∂_x p = -(λ / (2 D)) * |φ| * φ / dTot`. -/
def SatisfiesMixtureFluxPDE {n : ℕ} (lam D : ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (φ p : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ α, deriv (fun s ↦ d α s x) t +
      deriv (fun y ↦ massFraction (fun β ↦ d β t y) α * φ t y) x = 0) ∧
    deriv (fun s ↦ φ s x) t + deriv (fun y ↦ p t y) x =
      -(lam / (2 * D)) * (|φ t x| * φ t x / totalDensity (fun α ↦ d α t x))

lemma satisfiesMixtureFluxPDE_def {n : ℕ} (lam D : ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (φ p : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesMixtureFluxPDE lam D d φ p t x ↔
      (∀ α, deriv (fun s ↦ d α s x) t +
          deriv (fun y ↦ massFraction (fun β ↦ d β t y) α * φ t y) x = 0) ∧
        deriv (fun s ↦ φ s x) t + deriv (fun y ↦ p t y) x =
          -(lam / (2 * D)) * (|φ t x| * φ t x / totalDensity (fun α ↦ d α t x)) := by
  rfl

/-- Pointwise closed single-pipe non-ideal gas mixture PDE system at `(t, x)` combining mass-flux
conservation with the explicit linear-compressibility state law `linearMixturePressure R a T`. -/
def SatisfiesNonIdealPipePDE {n : ℕ} (lam D T : ℝ) (R a : Fin n → ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (φ p : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ α, deriv (fun s ↦ d α s x) t +
      deriv (fun y ↦ (d α t y / ∑ β, d β t y) * φ t y) x = 0) ∧
    deriv (fun s ↦ φ s x) t + deriv (fun y ↦ p t y) x =
      -(lam / (2 * D)) * (|φ t x| * φ t x / ∑ α, d α t x) ∧
    p t x = linearMixturePressure R a T (fun α ↦ d α t x)

lemma satisfiesNonIdealPipePDE_def {n : ℕ} (lam D T : ℝ) (R a : Fin n → ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (φ p : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesNonIdealPipePDE lam D T R a d φ p t x ↔
      (∀ α, deriv (fun s ↦ d α s x) t +
          deriv (fun y ↦ (d α t y / ∑ β, d β t y) * φ t y) x = 0) ∧
        deriv (fun s ↦ φ s x) t + deriv (fun y ↦ p t y) x =
          -(lam / (2 * D)) * (|φ t x| * φ t x / ∑ α, d α t x) ∧
        p t x = linearMixturePressure R a T (fun α ↦ d α t x) := by
  rfl

/-- Equivalence between `SatisfiesNonIdealPipePDE` and `SatisfiesMixtureFluxPDE` coupled with the
explicit linear-compressibility state equation `p(t, x) = linearMixturePressure R a T (d(t, x))`. -/
theorem satisfiesNonIdealPipePDE_iff_satisfiesMixtureFluxPDE {n : ℕ}
    (lam D T : ℝ) (R a : Fin n → ℝ)
    (d : Fin n → ℝ → ℝ → ℝ) (φ p : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesNonIdealPipePDE lam D T R a d φ p t x ↔
      SatisfiesMixtureFluxPDE lam D d φ p t x ∧
        p t x = linearMixturePressure R a T (fun α ↦ d α t x) := by
  simp only [SatisfiesNonIdealPipePDE, SatisfiesMixtureFluxPDE, massFraction, totalDensity]
  tauto

/-- Reduction of the zero-diffusion species advection equation `∂_t d^α + ∂_x (d^α v) = 0` to the
mass-flux form `∂_t d^α + ∂_x (c^α φ) = 0` when total density is locally nonvanishing around `x`
and `φ(t, y) = massFlux (totalDensity (d(t, y))) (v(t, y))` near `x`. -/
theorem species_flux_pde_of_zero_diffusion {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ}
    {v φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hd_ne : ∀ᶠ y in 𝓝 x, totalDensity (fun β ↦ d β t y) ≠ 0)
    (hφ : ∀ᶠ y in 𝓝 x, φ t y = massFlux (totalDensity (fun β ↦ d β t y)) (v t y))
    (hadv : ∀ α, deriv (fun s ↦ d α s x) t + deriv (fun y ↦ d α t y * v t y) x =
      (0 : Fin n → ℝ) α * deriv (deriv (fun y ↦ d α t y)) x) :
    ∀ α, deriv (fun s ↦ d α s x) t +
      deriv (fun y ↦ massFraction (fun β ↦ d β t y) α * φ t y) x = 0 := by
  intro α
  have hev : (fun y ↦ massFraction (fun β ↦ d β t y) α * φ t y) =ᶠ[𝓝 x]
      fun y ↦ d α t y * v t y := by
    filter_upwards [hd_ne, hφ] with y hy_ne hy_φ
    rw [hy_φ, ← partialMassFlux_eq_massFraction_mul_massFlux hy_ne (v t y) α, partialMassFlux,
      mul_comm]
  rw [hev.deriv_eq]
  simpa using hadv α

/-- Reduction of the horizontal momentum equation to flux form when `0 < totalDensity (d(t, x))`,
`φ` agrees with `massFlux` along `s ↦ (s, x)` near `t`, and the convective kinetic-energy gradient
is omitted. -/
theorem momentum_flux_pde_of_zero_kinetic {n : ℕ} {lam D : ℝ}
    {d : Fin n → ℝ → ℝ → ℝ} {v φ p : ℝ → ℝ → ℝ} {t x : ℝ}
    (hd_pos : 0 < totalDensity (fun α ↦ d α t x))
    (hφ_t : ∀ᶠ s in 𝓝 t, φ s x = massFlux (totalDensity (fun α ↦ d α s x)) (v s x))
    (hφ_x : φ t x = massFlux (totalDensity (fun α ↦ d α t x)) (v t x))
    (hmom : deriv (fun s ↦ totalDensity (fun α ↦ d α s x) * v s x) t +
        deriv (fun y ↦ p t y) x =
      -(lam / (2 * D)) * totalDensity (fun α ↦ d α t x) * v t x * |v t x|) :
    deriv (fun s ↦ φ s x) t + deriv (fun y ↦ p t y) x =
      -(lam / (2 * D)) * (|φ t x| * φ t x / totalDensity (fun α ↦ d α t x)) := by
  have hev_t : (fun s ↦ φ s x) =ᶠ[𝓝 t]
      fun s ↦ totalDensity (fun α ↦ d α s x) * v s x := by
    filter_upwards [hφ_t] with s hs
    rw [hs, massFlux, mul_comm]
  rw [hev_t.deriv_eq, hφ_x, ← darcyDrag_eq_flux_form hd_pos]
  linarith

/-- Total mass conservation `∂_t d + ∂_x φ = 0` recovered by summing the constituent mass-flux
conservation equations `∂_t d^α + ∂_x (c^α φ) = 0` over all `α : Fin n` whenever total mixture
density is nonzero in a neighborhood of `x`. -/
theorem total_mass_conservation_of_species_flux {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {dt_d dx_f : Fin n → ℝ} {t x : ℝ}
    (hdt : ∀ α, HasDerivAt (fun s ↦ d α s x) (dt_d α) t)
    (hdx : ∀ α, HasDerivAt (fun y ↦ massFraction (fun β ↦ d β t y) α * φ t y) (dx_f α) x)
    (hpde : ∀ α, dt_d α + dx_f α = 0)
    (hd_ne : ∀ᶠ y in 𝓝 x, totalDensity (fun β ↦ d β t y) ≠ 0) :
    deriv (fun s ↦ totalDensity (fun α ↦ d α s x)) t + deriv (φ t) x = 0 := by
  have hsum_t : HasDerivAt (fun s ↦ totalDensity (fun α ↦ d α s x)) (∑ α, dt_d α) t := by
    simpa [totalDensity_def, Finset.sum_fn] using HasDerivAt.sum fun α _ ↦ hdt α
  have hsum_x : HasDerivAt
      (fun y ↦ ∑ α, massFraction (fun β ↦ d β t y) α * φ t y) (∑ α, dx_f α) x := by
    simpa [Finset.sum_fn] using HasDerivAt.sum fun α _ ↦ hdx α
  have hev_φ : (fun y ↦ ∑ α, massFraction (fun β ↦ d β t y) α * φ t y) =ᶠ[𝓝 x] φ t := by
    filter_upwards [hd_ne] with y hy
    rw [← Finset.sum_mul, sum_massFraction_eq_one hy, one_mul]
  have hφ_deriv : HasDerivAt (φ t) (∑ α, dx_f α) x := hsum_x.congr_of_eventuallyEq hev_φ.symm
  rw [hsum_t.deriv, hφ_deriv.deriv, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun α _ ↦ hpde α

/-- Total mass conservation `∂_t d + ∂_x φ = 0` deduced directly from `SatisfiesMixtureFluxPDE`
when each partial density is differentiable in time at `t`, each constituent mass fraction is
differentiable in space at `x`, total mass flux `φ t` is differentiable at `x`, and total density
is nonzero in a neighborhood of `x`. -/
theorem total_mass_conservation_of_satisfiesMixtureFluxPDE {n : ℕ} {lam D : ℝ}
    {d : Fin n → ℝ → ℝ → ℝ} {φ p : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpde : SatisfiesMixtureFluxPDE lam D d φ p t x)
    (hdt : ∀ α, DifferentiableAt ℝ (fun s ↦ d α s x) t)
    (hdc : ∀ α, DifferentiableAt ℝ (fun y ↦ massFraction (fun β ↦ d β t y) α) x)
    (hdφ : DifferentiableAt ℝ (φ t) x)
    (hd_ne : ∀ᶠ y in 𝓝 x, totalDensity (fun β ↦ d β t y) ≠ 0) :
    deriv (fun s ↦ totalDensity (fun α ↦ d α s x)) t + deriv (φ t) x = 0 :=
  total_mass_conservation_of_species_flux
    (fun α ↦ (hdt α).hasDerivAt)
    (fun α ↦ ((hdc α).mul hdφ).hasDerivAt)
    hpde.1
    hd_ne

end SinglePipePDEs

end Papers.arxiv_2404_04451
