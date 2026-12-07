module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v3),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01218.BiProbabilityExtension
public import Papers.arxiv_2402_01218.QuantumUniformBound
public import Papers.arxiv_2402_01218.QubitAndCombs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Extension Theorem for Quantum Bi-Probabilities and Time-Interval Compatibility

This module formalizes the Kolmogorov extension theorem for multitime quantum bi-probabilities on
compact time intervals, the canonical master complex bi-measure and its Kronecker-delta and
uniform-limit integral formulas, projective compatibility across nested time intervals, the
classical single-trajectory diagonal-concentration reduction, and joint two-dimensional qubit
instantiations from Lonigro, Sakuldee, Cywiński, Chruściński, and Szańkowski, *Double or nothing:
a Kolmogorov extension theorem for multitime (bi)probabilities in quantum mechanics*
(`arXiv:2402.01218v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01218.quantumBiProbFamilyIcc`,
  `Papers.arxiv_2402_01218.isBiConsistentFamily_quantumBiProbFamilyIcc`,
  `Papers.arxiv_2402_01218.biProbL1Norm_quantumBiProbFamilyIcc_le`,
  `Papers.arxiv_2402_01218.isUniformlyBoundedBiProbFamily_quantumBiProbFamilyIcc`:
  compact-interval family of multitime quantum bi-probability kernels on `Set.Icc a b`, together
  with bi-consistency and uniform `ℓ¹` boundedness.
* `Papers.arxiv_2402_01218.unitaryPropagator_eq_of_eqOn_Icc`,
  `Papers.arxiv_2402_01218.evolvedProj_eq_of_eqOn_Icc`,
  `Papers.arxiv_2402_01218.quantumBiProb_eq_of_eqOn_Icc`,
  `Papers.arxiv_2402_01218.quantumBiProbFamilyIcc_eq_of_eqOn`,
  `Papers.arxiv_2402_01218.quantumBiProbFamilyIcc_extendIcc_eq`:
  localization invariance of unitary propagators, Heisenberg projectors, and compact-interval
  quantum bi-probability families when `0 ∈ Set.Icc a b`.
* `Papers.arxiv_2402_01218.quantum_biProbability_extension_Icc`,
  `Papers.arxiv_2402_01218.quantum_biProbability_extension_Icc_integral`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_cylinder`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_cylinder_diag`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_eq_iff`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_eq_of_eqOn`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_integral_biProb`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_integral_prob`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_integral_comp`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_univ_eq_one`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_tendsto_average`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_variation_le`,
  `Papers.arxiv_2402_01218.quantum_biProbability_extension_continuousOn_Icc`,
  `Papers.arxiv_2402_01218.quantum_biProbability_extension_zero_T`:
  existence and uniqueness of the master complex bi-measure extending multitime quantum
  bi-probabilities over compact intervals `[a, b]` and `[0, T]`, including local `ContinuousOn`
  Hamiltonians via `TauCeti.extendIcc`.
* `Papers.arxiv_2402_01218.iccInclusionEmb`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_map_restrictTrajPair`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_simultaneous_cylinder`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_simultaneous_integral`,
  `Papers.arxiv_2402_01218.quantumMasterMeasureIcc_tower_map`,
  `Papers.arxiv_2402_01218.classical_diagonal_biIntegral_eq_singleIntegral`,
  `Papers.arxiv_2402_01218.classical_diagonal_biIntegral_eq_zero_of_ne`,
  `Papers.arxiv_2402_01218.classical_diagonal_biIntegral_eq_ite`:
  subinterval order embeddings, pushforward restriction compatibility across nested compact
  intervals and monotone time-horizon towers, and reduction to classical single-trajectory
  integrals when the master measure concentrates on the trajectory diagonal.
* `Papers.arxiv_2402_01218.singletonOrderEmb`,
  `Papers.arxiv_2402_01218.pairOrderEmb`,
  `Papers.arxiv_2402_01218.qubit_quantumMasterMeasure_not_map_diag`,
  `Papers.arxiv_2402_01218.qubit_quantumMasterMeasure_nonclassical_and_no_infinite_horizon`:
  joint intended-domain instantiation on the two-dimensional qubit witnessing non-positivity,
  impossibility of single-trajectory diagonal representation, failure of sequential marginal
  consistency, and non-convergence of single-time marginals as `T → ∞`.

## Source correspondence

* Source paper: `arXiv:2402.01218v3` (`manuscript.tex`).
* Section 1.2 (`\label{eq:functional_biintegral}`,
  `manuscript.tex:138-150`) and Section 3 (`\label{eq:quantum_bi-prob}`,
  Theorem 3.1 `\label{thm:quantum_extension}`, `manuscript.tex:313-350, 622`) ↔
  `quantumBiProbFamilyIcc`, `isBiConsistentFamily_quantumBiProbFamilyIcc`,
  `isUniformlyBoundedBiProbFamily_quantumBiProbFamilyIcc`, `quantum_biProbability_extension_Icc`,
  `quantum_biProbability_extension_Icc_integral`, `quantumMasterMeasureIcc`,
  `quantumMasterMeasureIcc_integral_biProb`, `quantumMasterMeasureIcc_integral_prob`,
  `quantumMasterMeasureIcc_variation_le`, `quantum_biProbability_extension_continuousOn_Icc`, and
  `quantum_biProbability_extension_zero_T`.
* Section 4.1 (`\label{sec:the_matter_of_time}`, `manuscript.tex:626-664`) and Section 5
  (`manuscript.tex:149, 663, 831`) ↔ `iccInclusionEmb`,
  `quantumMasterMeasureIcc_map_restrictTrajPair`, `quantumMasterMeasureIcc_simultaneous_cylinder`,
  `quantumMasterMeasureIcc_simultaneous_integral`, `quantumMasterMeasureIcc_tower_map`,
  `classical_diagonal_biIntegral_eq_singleIntegral`, `classical_diagonal_biIntegral_eq_zero_of_ne`,
  `classical_diagonal_biIntegral_eq_ite`, `qubit_quantumMasterMeasure_not_map_diag`, and
  `qubit_quantumMasterMeasure_nonclassical_and_no_infinite_horizon`.

## Formalization Notes

None.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open Filter MeasureTheory Set Topology
open scoped ComplexOrder

/-! ### Compact-interval quantum bi-probability family and local Hamiltonian invariance -/

section QuantumBiProbFamilyIcc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Family of multitime quantum bi-probability kernels indexed by strictly increasing finite time
tuples in a compact interval `Set.Icc a b`. -/
def quantumBiProbFamilyIcc {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) (a b : ℝ) (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b)
    (fPlus fMinus : Fin (n + 1) → Ω) : ℂ :=
  quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus

/-- Function-level unfolding of `quantumBiProbFamilyIcc`. -/
theorem quantumBiProbFamilyIcc_def {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) (a b : ℝ) :
    quantumBiProbFamilyIcc ham ρ P a b =
      fun _ t fPlus fMinus ↦ quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  rfl

/-- Evaluation of `quantumBiProbFamilyIcc` on an ordered time tuple `t` and trajectory outcomes
`(fPlus, fMinus)`. -/
@[simp]
theorem quantumBiProbFamilyIcc_apply {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) (a b : ℝ) (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b)
    (fPlus fMinus : Fin (n + 1) → Ω) :
    quantumBiProbFamilyIcc ham ρ P a b n t fPlus fMinus =
      quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  rfl

/-- Compact-interval localization of the unitary propagator: two continuous Hamiltonian paths that
agree on `Set.Icc a b` generate identical unitary propagators between any times in `Set.Icc a b`. -/
theorem unitaryPropagator_eq_of_eqOn_Icc [CompleteSpace H] {ham₁ ham₂ : ℝ → (H →L[ℂ] H)}
    (hcont₁ : Continuous ham₁) (hcont₂ : Continuous ham₂) {a b : ℝ}
    (heq : Set.EqOn ham₁ ham₂ (Set.Icc a b)) {t s : ℝ} (ht : t ∈ Set.Icc a b)
    (hs : s ∈ Set.Icc a b) :
    unitaryPropagator ham₁ t s = unitaryPropagator ham₂ t s := by
  rw [unitaryPropagator_def, unitaryPropagator_def]
  exact TauCeti.linearPropagator_eq_of_eqOn (hcont₁.const_smul (-Complex.I))
    (hcont₂.const_smul (-Complex.I)) (fun r hr ↦ by dsimp; rw [heq hr]) ht hs

/-- Compact-interval localization of Heisenberg-evolved projectors when `0 ∈ Set.Icc a b`: two
continuous Hamiltonians agreeing on `Set.Icc a b` yield identical evolved operator families at
every time `t ∈ Set.Icc a b`. -/
theorem evolvedProj_eq_of_eqOn_Icc [CompleteSpace H] {Ω : Type*} {ham₁ ham₂ : ℝ → (H →L[ℂ] H)}
    (hcont₁ : Continuous ham₁) (hcont₂ : Continuous ham₂) (P : Ω →₀ (H →ₗ[ℂ] H))
    {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b) (heq : Set.EqOn ham₁ ham₂ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    evolvedProj ham₁ P t = evolvedProj ham₂ P t := by
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨ha0, h0b⟩
  ext f v
  simp only [evolvedProj_apply, unitaryPropagator_eq_of_eqOn_Icc hcont₁ hcont₂ heq h0 ht,
    unitaryPropagator_eq_of_eqOn_Icc hcont₁ hcont₂ heq ht h0]

/-- Compact-interval localization of multitime quantum bi-probabilities when `0 ∈ Set.Icc a b`:
two continuous Hamiltonians agreeing on `Set.Icc a b` produce identical quantum bi-probabilities
for every time tuple taking values in `Set.Icc a b`. -/
theorem quantumBiProb_eq_of_eqOn_Icc [CompleteSpace H] {Ω : Type*} {ham₁ ham₂ : ℝ → (H →L[ℂ] H)}
    (hcont₁ : Continuous ham₁) (hcont₂ : Continuous ham₂) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b)
    (heq : Set.EqOn ham₁ ham₂ (Set.Icc a b)) {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ j, t j ∈ Set.Icc a b) :
    quantumBiProb ham₁ ρ P t = quantumBiProb ham₂ ρ P t := by
  ext fPlus fMinus
  simp only [quantumBiProb_def]
  have hev : ∀ j : Fin n, evolvedProj ham₁ P (t j) = evolvedProj ham₂ P (t j) := fun j ↦
    evolvedProj_eq_of_eqOn_Icc hcont₁ hcont₂ P ha0 h0b heq (ht j)
  simp_rw [hev]

/-- When `0 ∈ Set.Icc a b`, `quantumBiProbFamilyIcc` depends only on the restriction of a
continuous Hamiltonian path to `Set.Icc a b`. -/
theorem quantumBiProbFamilyIcc_eq_of_eqOn [CompleteSpace H] {Ω : Type*}
    {ham₁ ham₂ : ℝ → (H →L[ℂ] H)} (hcont₁ : Continuous ham₁) (hcont₂ : Continuous ham₂)
    (ρ : H →ₗ[ℂ] H) (P : Ω →₀ (H →ₗ[ℂ] H)) {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b)
    (heq : Set.EqOn ham₁ ham₂ (Set.Icc a b)) :
    quantumBiProbFamilyIcc ham₁ ρ P a b = quantumBiProbFamilyIcc ham₂ ρ P a b := by
  ext n t fPlus fMinus
  simp only [quantumBiProbFamilyIcc_apply]
  exact congr_fun₂
    (quantumBiProb_eq_of_eqOn_Icc hcont₁ hcont₂ ρ P ha0 h0b heq fun j ↦ (t j).property)
    fPlus fMinus

/-- When `0 ∈ Set.Icc a b`, clamping a continuous Hamiltonian on `[a, b]` via `TauCeti.extendIcc`
leaves `quantumBiProbFamilyIcc` unchanged, and agrees with any continuous global extension of a
`ContinuousOn` Hamiltonian on `[a, b]`. -/
theorem quantumBiProbFamilyIcc_extendIcc_eq [CompleteSpace H] {Ω : Type*}
    {ham₁ ham : ℝ → (H →L[ℂ] H)} (hcont₁ : Continuous ham₁)
    {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b) (hcont : ContinuousOn ham (Set.Icc a b))
    (heq : Set.EqOn ham₁ ham (Set.Icc a b)) (ρ : H →ₗ[ℂ] H) (P : Ω →₀ (H →ₗ[ℂ] H)) :
    quantumBiProbFamilyIcc ham₁ ρ P a b =
      quantumBiProbFamilyIcc (TauCeti.extendIcc a b (ha0.trans h0b) ham) ρ P a b := by
  have hab : a ≤ b := ha0.trans h0b
  refine quantumBiProbFamilyIcc_eq_of_eqOn hcont₁
    (TauCeti.continuous_extendIcc_of_continuousOn hab hcont) ρ P ha0 h0b fun s hs ↦ ?_
  rw [TauCeti.extendIcc_of_mem hab ham hs, heq hs]

variable [FiniteDimensional ℂ H]

/-- For a continuous self-adjoint Hamiltonian and projective measurement, the compact-interval
family `quantumBiProbFamilyIcc ham ρ P a b` is bi-consistent. -/
theorem isBiConsistentFamily_quantumBiProbFamilyIcc {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    (a b : ℝ) :
    IsBiConsistentFamily (quantumBiProbFamilyIcc ham ρ P a b) := by
  rw [isBiConsistentFamily_iff]
  intro n t j fPlus fMinus
  simp only [quantumBiProbFamilyIcc_apply]
  exact quantumBiProb_biConsistent hcont hsa ρ hP (fun k ↦ (t k : ℝ)) j fPlus fMinus

/-- Explicit uniform `ℓ¹` bound for each member of `quantumBiProbFamilyIcc ham ρ P a b` when
`a ≤ b`. -/
theorem biProbL1Norm_quantumBiProbFamilyIcc_le {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) :
    biProbL1Norm (quantumBiProbFamilyIcc ham ρ P a b n t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) := by
  have hmono : Monotone (fun j : Fin (n + 1) ↦ (t j : ℝ)) :=
    fun _ _ hij ↦ Subtype.coe_le_coe.mpr (t.monotone hij)
  exact biProbL1Norm_quantumBiProb_le_Icc hcont hsa hρ hP hab hmono fun j ↦ (t j).property

/-- For a continuous self-adjoint Hamiltonian, density operator, and projective measurement on a
finite-dimensional Hilbert space, `quantumBiProbFamilyIcc ham ρ P a b` is uniformly bounded in
`ℓ¹` norm over `Set.Icc a b` (`a ≤ b`). -/
theorem isUniformlyBoundedBiProbFamily_quantumBiProbFamilyIcc {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {a b : ℝ} (hab : a ≤ b) :
    IsUniformlyBoundedBiProbFamily (quantumBiProbFamilyIcc ham ρ P a b) :=
  isUniformlyBoundedBiProbFamily_iff.mpr
    ⟨(Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖),
      biProbL1Norm_quantumBiProbFamilyIcc_le hcont hsa hρ hP hab⟩

end QuantumBiProbFamilyIcc

/-! ### Extension theorem for quantum bi-probabilities and canonical master bi-measure -/

section QuantumBiProbabilityExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Kolmogorov extension theorem for multitime quantum bi-probabilities on a compact interval
`[a, b]`: there exists a unique complex measure on `(Set.Icc a b → Ω) × (Set.Icc a b → Ω)` whose
cylinder values coincide with `quantumBiProb`. -/
theorem quantum_biProbability_extension_Icc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    ∃! 𝒬 : ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω),
        𝒬 { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  simpa only [quantumBiProbFamilyIcc_apply] using
    biProbability_extension_theorem (quantumBiProbFamilyIcc ham ρ P a b)
      (isBiConsistentFamily_quantumBiProbFamilyIcc hcont hsa ρ hP a b)
      (isUniformlyBoundedBiProbFamily_quantumBiProbFamilyIcc hcont hsa hρ hP hab)

/-- Integral-form Kolmogorov extension theorem for multitime quantum bi-probabilities on a compact
interval `[a, b]`: there exists a unique complex measure on `(Set.Icc a b → Ω) × (Set.Icc a b → Ω)`
whose Kronecker-delta product integrals recover `quantumBiProb`. -/
theorem quantum_biProbability_extension_Icc_integral {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    ∃! 𝒬 : ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω),
        ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
            (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; 𝒬] =
          quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  simpa only [quantumBiProbFamilyIcc_apply] using
    biProbability_extension_theorem_integral (quantumBiProbFamilyIcc ham ρ P a b)
      (isBiConsistentFamily_quantumBiProbFamilyIcc hcont hsa ρ hP a b)
      (isUniformlyBoundedBiProbFamily_quantumBiProbFamilyIcc hcont hsa hρ hP hab)

/-- Canonical master complex bi-measure on `(Set.Icc a b → Ω) × (Set.Icc a b → Ω)` uniquely
extending the multitime quantum bi-probability family over `Set.Icc a b`. -/
def quantumMasterMeasureIcc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)) :=
  (quantum_biProbability_extension_Icc hcont hsa hρ hP hab).exists.choose

/-- Definitional unfolding of `quantumMasterMeasureIcc`. -/
theorem quantumMasterMeasureIcc_def {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    quantumMasterMeasureIcc hcont hsa hρ hP hab =
      (quantum_biProbability_extension_Icc hcont hsa hρ hP hab).exists.choose := by
  rfl

/-- Cylinder evaluation of `quantumMasterMeasureIcc` on an ordered time tuple `t` and trajectory
outcomes `(fPlus, fMinus)`. -/
@[simp]
theorem quantumMasterMeasureIcc_cylinder {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω) :
    (quantumMasterMeasureIcc hcont hsa hρ hP hab)
        { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
      quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  exact (quantum_biProbability_extension_Icc hcont hsa hρ hP hab).exists.choose_spec n t fPlus
    fMinus

/-- Diagonal cylinder evaluation of `quantumMasterMeasureIcc` recovers the sequential projective
measurement probability `quantumProb`. -/
theorem quantumMasterMeasureIcc_cylinder_diag {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (f : Fin (n + 1) → Ω) :
    (quantumMasterMeasureIcc hcont hsa hρ hP hab)
        { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = f j ∧ p.2 (t j) = f j } =
      quantumProb ham ρ P (fun j ↦ (t j : ℝ)) f := by
  exact (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab n t f f).trans
    (quantumProb_def ham ρ P (fun j ↦ (t j : ℝ)) f).symm

/-- Uniqueness characterization of `quantumMasterMeasureIcc`: a complex measure on
`(Set.Icc a b → Ω) × (Set.Icc a b → Ω)` equals `quantumMasterMeasureIcc` if and only if it matches
`quantumBiProb` on all finite ordered cylinder sets. -/
theorem quantumMasterMeasureIcc_eq_iff {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    {𝒬 : ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω))} :
    𝒬 = quantumMasterMeasureIcc hcont hsa hρ hP hab ↔
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω),
        𝒬 { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  refine ⟨fun hEq ↦ hEq ▸ quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab, fun h𝒬 ↦ ?_⟩
  have hex := quantum_biProbability_extension_Icc hcont hsa hρ hP hab
  exact hex.unique h𝒬 (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab)

/-- When `0 ∈ Set.Icc a b`, `quantumMasterMeasureIcc` depends only on the restriction of the
continuous self-adjoint Hamiltonian path to `Set.Icc a b`. -/
theorem quantumMasterMeasureIcc_eq_of_eqOn {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham₁ ham₂ : ℝ → (H →L[ℂ] H)}
    (hcont₁ : Continuous ham₁) (hsa₁ : ∀ s, IsSelfAdjoint (ham₁ s))
    (hcont₂ : Continuous ham₂) (hsa₂ : ∀ s, IsSelfAdjoint (ham₂ s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b) (heq : Set.EqOn ham₁ ham₂ (Set.Icc a b)) :
    quantumMasterMeasureIcc hcont₁ hsa₁ hρ hP (ha0.trans h0b) =
      quantumMasterMeasureIcc hcont₂ hsa₂ hρ hP (ha0.trans h0b) := by
  rw [quantumMasterMeasureIcc_eq_iff]
  intro n t fPlus fMinus
  rw [quantumMasterMeasureIcc_cylinder]
  exact congr_fun₂
    (quantumBiProb_eq_of_eqOn_Icc hcont₁ hcont₂ ρ P ha0 h0b heq fun j ↦ (t j).property)
    fPlus fMinus

/-- Kronecker-delta bi-trajectory integral representation of `quantumBiProb` against
`quantumMasterMeasureIcc`. -/
theorem quantumMasterMeasureIcc_integral_biProb {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω) :
    ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hab] =
      quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  exact biProbability_extension_integral_delta (B := quantumBiProbFamilyIcc ham ρ P a b)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab) n t fPlus fMinus

/-- Diagonal Kronecker-delta bi-trajectory integral representation of sequential measurement
probabilities `quantumProb` against `quantumMasterMeasureIcc`. -/
theorem quantumMasterMeasureIcc_integral_prob {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (f : Fin (n + 1) → Ω) :
    ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = f j then (1 : ℂ) else 0) *
        (if p.2 (t j) = f j then (1 : ℂ) else 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hab] =
      quantumProb ham ρ P (fun j ↦ (t j : ℝ)) f := by
  exact (quantumMasterMeasureIcc_integral_biProb hcont hsa hρ hP hab n t f f).trans
    (quantumProb_def ham ρ P (fun j ↦ (t j : ℝ)) f).symm

/-- Integrating any finite-coordinate observable `p ↦ X (p.1 ∘ t) (p.2 ∘ t)` against
`quantumMasterMeasureIcc` yields the finite-tuple expectation `biProbAverage`. -/
theorem quantumMasterMeasureIcc_integral_comp {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (X : (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ) :
    ∫ᵛ p, X (p.1 ∘ t) (p.2 ∘ t)
      ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hab] =
      biProbAverage (quantumBiProb ham ρ P (fun j ↦ (t j : ℝ))) X := by
  exact biProbability_extension_integral_comp (B := quantumBiProbFamilyIcc ham ρ P a b)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab) n t X

/-- One-point order embedding `Fin 1 ↪o I` mapping `0` to `x`. -/
def singletonOrderEmb {I : Type*} [LinearOrder I] (x : I) : Fin 1 ↪o I :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x)
    (fun i j hij ↦ absurd hij (by simp [Subsingleton.elim i j]))

/-- Function-level unfolding of `singletonOrderEmb`. -/
theorem singletonOrderEmb_def {I : Type*} [LinearOrder I] (x : I) :
    singletonOrderEmb x =
      OrderEmbedding.ofStrictMono (fun _ ↦ x)
        (fun i j hij ↦ absurd hij (by simp [Subsingleton.elim i j])) := by
  rfl

/-- Evaluation of `singletonOrderEmb`. -/
@[simp]
theorem singletonOrderEmb_apply {I : Type*} [LinearOrder I] (x : I) (i : Fin 1) :
    singletonOrderEmb x i = x := by
  rfl

/-- Normalization of `quantumMasterMeasureIcc`: the total measure of the trajectory-pair space
equals `1`. -/
@[simp]
theorem quantumMasterMeasureIcc_univ_eq_one {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    (quantumMasterMeasureIcc hcont hsa hρ hP hab) Set.univ = 1 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let t₀ : Fin 1 ↪o Set.Icc a b := singletonOrderEmb ⟨a, Set.left_mem_Icc.mpr hab⟩
  rw [biProbability_extension_univ_eq (B := quantumBiProbFamilyIcc ham ρ P a b)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab) 0 t₀]
  exact quantumBiProb_sum_eq_one hcont hsa hρ hP (fun j ↦ (t₀ j : ℝ))

/-- Uniform-limit master average convergence for `quantumMasterMeasureIcc`. -/
theorem quantumMasterMeasureIcc_tendsto_average {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b)
    {n_seq : ℕ → ℕ} {t_seq : ∀ k, Fin (n_seq k + 1) ↪o Set.Icc a b}
    {X_seq : ∀ k, (Fin (n_seq k + 1) → Ω) → (Fin (n_seq k + 1) → Ω) → ℂ}
    {𝒳 : ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)) → ℂ}
    (hunif : TendstoUniformly
      (fun k (p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω)) ↦
        X_seq k (p.1 ∘ t_seq k) (p.2 ∘ t_seq k)) 𝒳 Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ biProbAverage (quantumBiProb ham ρ P (fun j ↦ (t_seq k j : ℝ))) (X_seq k))
      Filter.atTop
      (nhds (∫ᵛ p, 𝒳 p
        ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hab])) := by
  exact biProbability_extension_tendsto_average (B := quantumBiProbFamilyIcc ham ρ P a b)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab) hunif

/-- Total variation bound for `quantumMasterMeasureIcc` in terms of the Hilbert-space dimension
and the integrated operator norm of the Hamiltonian over `[a, b]`. -/
theorem quantumMasterMeasureIcc_variation_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b : ℝ} (hab : a ≤ b) :
    (quantumMasterMeasureIcc hcont hsa hρ hP hab).variation.real Set.univ ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  exact biProbability_extension_variation_le (B := quantumBiProbFamilyIcc ham ρ P a b)
    (isBiConsistentFamily_quantumBiProbFamilyIcc hcont hsa ρ hP a b)
    (biProbL1Norm_quantumBiProbFamilyIcc_le hcont hsa hρ hP hab)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab)

/-- Extension theorem for a Hamiltonian path assumed continuous and self-adjoint only on the
compact interval `Set.Icc a b`, extended canonically via `TauCeti.extendIcc a b hab ham`. -/
theorem quantum_biProbability_extension_continuousOn_Icc {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn ham (Set.Icc a b))
    (hsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) :
    (∃! 𝒬 : ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω),
        𝒬 { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          quantumBiProb (TauCeti.extendIcc a b hab ham) ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus) ∧
    ∀ 𝒬 : ComplexMeasure ((Set.Icc a b → Ω) × (Set.Icc a b → Ω)),
      (∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc a b) (fPlus fMinus : Fin (n + 1) → Ω),
        𝒬 { p : (Set.Icc a b → Ω) × (Set.Icc a b → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          quantumBiProb (TauCeti.extendIcc a b hab ham) ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus) →
        𝒬.variation.real Set.univ ≤
          (Module.finrank ℂ H : ℝ) ^ 2 *
            Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) := by
  have hcont' : Continuous (TauCeti.extendIcc a b hab ham) :=
    TauCeti.continuous_extendIcc_of_continuousOn hab hcont
  have hsa' : ∀ s, IsSelfAdjoint (TauCeti.extendIcc a b hab ham s) := fun s ↦ by
    rw [TauCeti.extendIcc_apply]
    exact hsa _ (Set.projIcc a b hab s).property
  refine ⟨quantum_biProbability_extension_Icc hcont' hsa' hρ hP hab, fun 𝒬 h𝒬 ↦ ?_⟩
  have hEq : 𝒬 = quantumMasterMeasureIcc hcont' hsa' hρ hP hab :=
    (quantumMasterMeasureIcc_eq_iff hcont' hsa' hρ hP hab).mpr h𝒬
  have hint : ∫ s in a..b, ‖TauCeti.extendIcc a b hab ham s‖ = ∫ s in a..b, ‖ham s‖ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [TauCeti.extendIcc_of_mem hab ham hs]
  rw [hEq, ← hint]
  exact quantumMasterMeasureIcc_variation_le hcont' hsa' hρ hP hab

/-- Specialization of the quantum bi-probability extension theorem to the compact horizon
`[0, T]` (`0 ≤ T`). -/
theorem quantum_biProbability_extension_zero_T {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {T : ℝ} (hT : 0 ≤ T) :
    ∃! 𝒬 : ComplexMeasure ((Set.Icc (0 : ℝ) T → Ω) × (Set.Icc (0 : ℝ) T → Ω)),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc (0 : ℝ) T) (fPlus fMinus : Fin (n + 1) → Ω),
        𝒬 { p : (Set.Icc (0 : ℝ) T → Ω) × (Set.Icc (0 : ℝ) T → Ω) |
          ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
          quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus := by
  exact quantum_biProbability_extension_Icc hcont hsa hρ hP hT

end QuantumBiProbabilityExtension

/-! ### Nested time intervals, projective tower compatibility, and classical diagonal limit -/

section TimeIntervalCompatibilityAndClassicalLimit

/-- Order embedding of a compact subinterval `Set.Icc a b` into a larger compact interval
`Set.Icc a' b'` when `a' ≤ a` and `b ≤ b'`. -/
def iccInclusionEmb {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    Set.Icc a b ↪o Set.Icc a' b' :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ ⟨(x : ℝ), ha.trans x.2.1, x.2.2.trans hb⟩)
    (fun _ _ h ↦ h)

/-- Function-level unfolding of `iccInclusionEmb`. -/
theorem iccInclusionEmb_def {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    iccInclusionEmb ha hb =
      OrderEmbedding.ofStrictMono
        (fun x ↦ ⟨(x : ℝ), ha.trans x.2.1, x.2.2.trans hb⟩)
        (fun _ _ h ↦ h) := by
  rfl

/-- Pointwise evaluation of `iccInclusionEmb`. -/
@[simp]
theorem iccInclusionEmb_apply {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    (x : Set.Icc a b) :
    iccInclusionEmb ha hb x = ⟨(x : ℝ), ha.trans x.2.1, x.2.2.trans hb⟩ := by
  rfl

/-- Reflexivity of `iccInclusionEmb`. -/
@[simp]
theorem iccInclusionEmb_refl (a b : ℝ) :
    iccInclusionEmb (le_refl a) (le_refl b) = RelEmbedding.refl (· ≤ ·) := by
  ext x; rfl

/-- Transitivity of `iccInclusionEmb` across nested compact intervals. -/
@[simp]
theorem iccInclusionEmb_trans {a b a' b' a'' b'' : ℝ} (ha₁ : a'' ≤ a') (hb₁ : b' ≤ b'')
    (ha₂ : a' ≤ a) (hb₂ : b ≤ b') :
    (iccInclusionEmb ha₂ hb₂).trans (iccInclusionEmb ha₁ hb₁) =
      iccInclusionEmb (ha₁.trans ha₂) (hb₂.trans hb₁) := by
  ext x; rfl

/-- Functorial identity law for `restrictTrajPair`. -/
@[simp]
theorem restrictTrajPair_refl (I Ω : Type*) [Preorder I] :
    restrictTrajPair (Ω := Ω) (RelEmbedding.refl (· ≤ ·) : I ↪o I) = id := by
  ext p <;> simp [restrictTrajPair_apply]

/-- Functorial composition law for `restrictTrajPair` across composable order embeddings. -/
theorem restrictTrajPair_comp {I J K Ω : Type*} [Preorder I] [Preorder J] [Preorder K]
    (ι₁ : K ↪o J) (ι₂ : J ↪o I) :
    restrictTrajPair (Ω := Ω) ι₁ ∘ restrictTrajPair (Ω := Ω) ι₂ =
      restrictTrajPair (Ω := Ω) (ι₁.trans ι₂) := by
  ext p <;> simp [restrictTrajPair_apply]

section IntervalTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Subinterval restriction compatibility: pushing forward `quantumMasterMeasureIcc` from a larger
compact interval `[a', b']` to a subinterval `[a, b]` (`a' ≤ a ≤ b ≤ b'`) along `restrictTrajPair`
recovers `quantumMasterMeasureIcc` on `[a, b]`. -/
theorem quantumMasterMeasureIcc_map_restrictTrajPair {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {a b a' b' : ℝ}
    (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b') :
    (quantumMasterMeasureIcc hcont hsa hρ hP (ha.trans (hab.trans hb))).map
        (restrictTrajPair (iccInclusionEmb ha hb)) =
      quantumMasterMeasureIcc hcont hsa hρ hP hab := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  exact biProbability_extension_map_restrictTrajPair (B := quantumBiProbFamilyIcc ham ρ P a' b')
    (iccInclusionEmb ha hb)
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP (ha.trans (hab.trans hb)))
    (quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hab)

/-- Simultaneous cylinder extension across nested horizons `0 ≤ T ≤ T'`: for any ordered tuple `t`
in `Set.Icc 0 T`, the master measures on `[0, T]` and `[0, T']` assign the same value
`quantumBiProb` to the corresponding cylinder events. -/
theorem quantumMasterMeasureIcc_simultaneous_cylinder {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T')
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc (0 : ℝ) T) (fPlus fMinus : Fin (n + 1) → Ω) :
    quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus =
        (quantumMasterMeasureIcc hcont hsa hρ hP hT)
          { p : (Set.Icc (0 : ℝ) T → Ω) × (Set.Icc (0 : ℝ) T → Ω) |
            ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } ∧
      (quantumMasterMeasureIcc hcont hsa hρ hP hT)
          { p : (Set.Icc (0 : ℝ) T → Ω) × (Set.Icc (0 : ℝ) T → Ω) |
            ∀ j : Fin (n + 1), p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
        (quantumMasterMeasureIcc hcont hsa hρ hP (hT.trans hTT'))
          { p : (Set.Icc (0 : ℝ) T' → Ω) × (Set.Icc (0 : ℝ) T' → Ω) |
            ∀ j : Fin (n + 1),
              p.1 (iccInclusionEmb le_rfl hTT' (t j)) = fPlus j ∧
                p.2 (iccInclusionEmb le_rfl hTT' (t j)) = fMinus j } := by
  have h1 := quantumMasterMeasureIcc_cylinder hcont hsa hρ hP hT n t fPlus fMinus
  have h2 := quantumMasterMeasureIcc_cylinder hcont hsa hρ hP (hT.trans hTT') n
    (t.trans (iccInclusionEmb le_rfl hTT')) fPlus fMinus
  exact ⟨h1.symm, h1.trans h2.symm⟩

/-- Simultaneous Kronecker-delta integral extension across nested horizons `0 ≤ T ≤ T'`: any
multitime quantum bi-probability confined to `[0, T]` is represented simultaneously as a
Kronecker-delta integral against the master measure on `[0, T]` and against the master measure on
`[0, T']`. -/
theorem quantumMasterMeasureIcc_simultaneous_integral {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T')
    (n : ℕ) (t : Fin (n + 1) ↪o Set.Icc (0 : ℝ) T) (fPlus fMinus : Fin (n + 1) → Ω) :
    quantumBiProb ham ρ P (fun j ↦ (t j : ℝ)) fPlus fMinus =
        ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
            (if p.2 (t j) = fMinus j then (1 : ℂ) else 0))
          ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hT] ∧
      ∫ᵛ p, (∏ j : Fin (n + 1), (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
            (if p.2 (t j) = fMinus j then (1 : ℂ) else 0))
          ∂[ContinuousLinearMap.mul ℝ ℂ; quantumMasterMeasureIcc hcont hsa hρ hP hT] =
        ∫ᵛ p, (∏ j : Fin (n + 1),
            (if p.1 (iccInclusionEmb le_rfl hTT' (t j)) = fPlus j then (1 : ℂ) else 0) *
              (if p.2 (iccInclusionEmb le_rfl hTT' (t j)) = fMinus j then (1 : ℂ) else 0))
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            quantumMasterMeasureIcc hcont hsa hρ hP (hT.trans hTT')] := by
  have h1 := quantumMasterMeasureIcc_integral_biProb hcont hsa hρ hP hT n t fPlus fMinus
  have h2 := quantumMasterMeasureIcc_integral_biProb hcont hsa hρ hP (hT.trans hTT') n
    (t.trans (iccInclusionEmb le_rfl hTT')) fPlus fMinus
  exact ⟨h1.symm, h1.trans h2.symm⟩

/-- Projective tower compatibility for a monotone sequence of finite time horizons `T : ℕ → ℝ`
(`0 ≤ T k`): for all `k ≤ m`, restricting the master bi-measure on `[0, T m]` to `[0, T k]`
recovers the master bi-measure on `[0, T k]`. -/
theorem quantumMasterMeasureIcc_tower_map {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {T : ℕ → ℝ} (hT0 : ∀ k, 0 ≤ T k)
    (hmono : Monotone T) {k m : ℕ} (hkm : k ≤ m) :
    (quantumMasterMeasureIcc hcont hsa hρ hP (hT0 m)).map
        (restrictTrajPair (iccInclusionEmb le_rfl (hmono hkm))) =
      quantumMasterMeasureIcc hcont hsa hρ hP (hT0 k) := by
  exact quantumMasterMeasureIcc_map_restrictTrajPair hcont hsa hρ hP le_rfl (hT0 k) (hmono hkm)

end IntervalTower

/-! ### Classical single-trajectory diagonal-concentration reduction -/

private lemma measurableSet_singleTrajCylinder {I Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : ℕ} (t : Fin m → I) (f : Fin m → Ω) :
    MeasurableSet { g : I → Ω | ∀ j : Fin m, g (t j) = f j } := by
  have hEq : { g : I → Ω | ∀ j : Fin m, g (t j) = f j } =
      ⋂ j : Fin m, (fun g : I → Ω ↦ g (t j)) ⁻¹' {f j} := by ext g; simp
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ measurable_pi_apply (t j) (measurableSet_singleton (f j))

private lemma measurableSet_pairTrajCylinder {I Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : ℕ} (t : Fin m → I) (fPlus fMinus : Fin m → Ω) :
    MeasurableSet
      { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } := by
  have hEq : { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } =
      ⋂ j : Fin m, ((fun p : (I → Ω) × (I → Ω) ↦ p.1 (t j)) ⁻¹' {fPlus j}) ∩
        ((fun p : (I → Ω) × (I → Ω) ↦ p.2 (t j)) ⁻¹' {fMinus j}) := by ext p; simp
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦
    (((measurable_pi_apply (t j)).comp measurable_fst) (measurableSet_singleton _)).inter
      (((measurable_pi_apply (t j)).comp measurable_snd) (measurableSet_singleton _))

private lemma integral_single_delta_prod_eq_apply {I Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : ComplexMeasure (I → Ω)) {m : ℕ} (t : Fin m → I)
    (f : Fin m → Ω) :
    ∫ᵛ g, (∏ j : Fin m, if g (t j) = f j then (1 : ℂ) else 0)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      μ { g : I → Ω | ∀ j : Fin m, g (t j) = f j } := by
  let S : Set (I → Ω) := { g : I → Ω | ∀ j : Fin m, g (t j) = f j }
  have hfun : (fun g : I → Ω ↦ ∏ j : Fin m, if g (t j) = f j then (1 : ℂ) else 0) =
      S.indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun g ↦ by
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem hg]
        exact Finset.prod_eq_one fun j _ ↦ by simp [hg j]
      · rw [Set.indicator_of_notMem hg]
        simp only [S, Set.mem_ofPred, not_forall] at hg
        obtain ⟨j₀, hj₀⟩ := hg
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  rw [hfun]
  exact complexMeasure_integral_indicator_one μ (measurableSet_singleTrajCylinder t f)

private lemma integral_pair_delta_prod_eq_apply {I Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (𝒬 : ComplexMeasure ((I → Ω) × (I → Ω))) {m : ℕ}
    (t : Fin m → I) (fPlus fMinus : Fin m → Ω) :
    ∫ᵛ p, (∏ j : Fin m, (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; 𝒬] =
      𝒬 { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } := by
  let S : Set ((I → Ω) × (I → Ω)) :=
    { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j }
  have hfun : (fun p : (I → Ω) × (I → Ω) ↦ ∏ j : Fin m,
      (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0)) = S.indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun p ↦ by
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        exact Finset.prod_eq_one fun j _ ↦ by obtain ⟨h1, h2⟩ := hp j; simp [h1, h2]
      · rw [Set.indicator_of_notMem hp]
        simp only [S, Set.mem_ofPred, not_forall] at hp
        obtain ⟨j₀, hj₀⟩ := hp
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        by_cases h1 : p.1 (t j₀) = fPlus j₀
        · have h2 : p.2 (t j₀) ≠ fMinus j₀ := fun h2 ↦ hj₀ ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
  rw [hfun]
  exact complexMeasure_integral_indicator_one 𝒬 (measurableSet_pairTrajCylinder t fPlus fMinus)

/-- Classical diagonal-concentration reduction: if a trajectory-pair measure is the diagonal
pushforward `μ.map (fun g ↦ (g, g))` of a single-trajectory measure `μ`, then its diagonal
bi-trajectory Kronecker-delta integral reduces to the classical single-trajectory Kronecker-delta
integral against `μ`. -/
theorem classical_diagonal_biIntegral_eq_singleIntegral {I Ω : Type*} [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : ComplexMeasure (I → Ω)) {m : ℕ}
    (t : Fin m → I) (f : Fin m → Ω) :
    ∫ᵛ p, (∏ j : Fin m, (if p.1 (t j) = f j then (1 : ℂ) else 0) *
        (if p.2 (t j) = f j then (1 : ℂ) else 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map (fun g ↦ (g, g))] =
      ∫ᵛ g, (∏ j : Fin m, if g (t j) = f j then (1 : ℂ) else 0)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hdiag : Measurable (fun g : I → Ω ↦ (g, g)) := measurable_id.prodMk measurable_id
  rw [integral_pair_delta_prod_eq_apply, integral_single_delta_prod_eq_apply,
    VectorMeasure.map_apply _ hdiag (measurableSet_pairTrajCylinder t f f)]
  exact congr_arg μ (by ext g; simp)

/-- Off-diagonal vanishing for diagonal trajectory-pair pushforwards: if `∃ j, fPlus j ≠ fMinus j`,
then the bi-trajectory Kronecker-delta integral against `μ.map (fun g ↦ (g, g))` vanishes. -/
theorem classical_diagonal_biIntegral_eq_zero_of_ne {I Ω : Type*} [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : ComplexMeasure (I → Ω)) {m : ℕ}
    (t : Fin m → I) {fPlus fMinus : Fin m → Ω} (hne : ∃ j : Fin m, fPlus j ≠ fMinus j) :
    ∫ᵛ p, (∏ j : Fin m, (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map (fun g ↦ (g, g))] = 0 := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hdiag : Measurable (fun g : I → Ω ↦ (g, g)) := measurable_id.prodMk measurable_id
  rw [integral_pair_delta_prod_eq_apply,
    VectorMeasure.map_apply _ hdiag (measurableSet_pairTrajCylinder t fPlus fMinus)]
  have hempty : (fun g : I → Ω ↦ (g, g)) ⁻¹'
      { p : (I → Ω) × (I → Ω) | ∀ j : Fin m, p.1 (t j) = fPlus j ∧ p.2 (t j) = fMinus j } = ∅ :=
    Set.eq_empty_of_forall_notMem fun g hg ↦ hj₀ ((hg j₀).1.symm.trans (hg j₀).2)
  rw [hempty, VectorMeasure.empty]

/-- Complete Kronecker-delta characterization of a diagonal trajectory-pair pushforward
`μ.map (fun g ↦ (g, g))`. -/
theorem classical_diagonal_biIntegral_eq_ite {I Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : ComplexMeasure (I → Ω)) {m : ℕ} (t : Fin m → I)
    (fPlus fMinus : Fin m → Ω) :
    ∫ᵛ p, (∏ j : Fin m, (if p.1 (t j) = fPlus j then (1 : ℂ) else 0) *
        (if p.2 (t j) = fMinus j then (1 : ℂ) else 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map (fun g ↦ (g, g))] =
      if fPlus = fMinus then
        ∫ᵛ g, (∏ j : Fin m, if g (t j) = fPlus j then (1 : ℂ) else 0)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      else 0 := by
  split_ifs with hEq
  · subst hEq
    exact classical_diagonal_biIntegral_eq_singleIntegral μ t fPlus
  · have hne : ∃ j : Fin m, fPlus j ≠ fMinus j := by
      by_contra hall
      push Not at hall
      exact hEq (funext hall)
    exact classical_diagonal_biIntegral_eq_zero_of_ne μ t hne

end TimeIntervalCompatibilityAndClassicalLimit

/-! ### Joint two-dimensional qubit instantiation and infinite-horizon obstruction -/

section QubitMasterMeasureInstantiation

/-- Two-point order embedding `Fin 2 ↪o I` mapping `0 ↦ x` and `1 ↦ y` for `x < y`. -/
def pairOrderEmb {I : Type*} [LinearOrder I] {x y : I} (hxy : x < y) : Fin 2 ↪o I :=
  OrderEmbedding.ofStrictMono ![x, y] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Function-level unfolding of `pairOrderEmb`. -/
theorem pairOrderEmb_def {I : Type*} [LinearOrder I] {x y : I} (hxy : x < y) :
    pairOrderEmb hxy =
      OrderEmbedding.ofStrictMono ![x, y] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all := by
  rfl

/-- Evaluation of `pairOrderEmb` at index `0`. -/
@[simp]
theorem pairOrderEmb_zero {I : Type*} [LinearOrder I] {x y : I} (hxy : x < y) :
    pairOrderEmb hxy 0 = x := by
  rfl

/-- Evaluation of `pairOrderEmb` at index `1`. -/
@[simp]
theorem pairOrderEmb_one {I : Type*} [LinearOrder I] {x y : I} (hxy : x < y) :
    pairOrderEmb hxy 1 = y := by
  rfl

/-- No single-trajectory complex measure `μ` on `Set.Icc 0 π → Fin 2` can represent the canonical
qubit master bi-measure for `qubitRhoPlus` via the diagonal pushforward `μ.map (fun g ↦ (g, g))`. -/
theorem qubit_quantumMasterMeasure_not_map_diag :
    ¬ ∃ μ : ComplexMeasure (Set.Icc (0 : ℝ) Real.pi → Fin 2),
      quantumMasterMeasureIcc (continuous_qubitHamiltonian 1) (isSelfAdjoint_qubitHamiltonian 1)
        isDensityOperator_qubitRhoPlus isProjectiveMeasurement_qubitPauliZPVM Real.pi_pos.le =
        μ.map (fun g ↦ (g, g)) := by
  rintro ⟨μ, hμ⟩
  let sHalf : Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.pi / 2, div_nonneg Real.pi_pos.le zero_le_two, by linarith [Real.pi_pos]⟩
  let sPi : Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
  have hlt : sHalf < sPi := Subtype.mk_lt_mk.mpr (by linarith [Real.pi_pos])
  let t₁ : Fin 1 ↪o Set.Icc (0 : ℝ) Real.pi := singletonOrderEmb sPi
  let t₂ : Fin 2 ↪o Set.Icc (0 : ℝ) Real.pi := pairOrderEmb hlt
  have ht₁_coe : (fun j : Fin 1 ↦ (t₁ j : ℝ)) = ![Real.pi] := by
    ext j; fin_cases j; rfl
  have ht₂_coe : (fun j : Fin 2 ↦ (t₂ j : ℝ)) = ![Real.pi / 2, Real.pi] := by
    ext j; fin_cases j <;> rfl
  obtain ⟨_, _, hne_prob⟩ := qubit_twoTime_kolmogorov_inconsistent
  have hsingle : μ { g : Set.Icc (0 : ℝ) Real.pi → Fin 2 | ∀ j : Fin 1, g (t₁ j) = (![0] : _) j } =
      quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM ![Real.pi] ![0] := by
    rw [← integral_single_delta_prod_eq_apply, ← classical_diagonal_biIntegral_eq_singleIntegral,
      ← hμ, quantumMasterMeasureIcc_integral_prob, ht₁_coe]
  have hpair : ∀ a : Fin 2,
      μ { g : Set.Icc (0 : ℝ) Real.pi → Fin 2 | ∀ j : Fin 2, g (t₂ j) = (![a, 0] : _) j } =
        quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM
          ![Real.pi / 2, Real.pi] ![a, 0] := fun a ↦ by
    rw [← integral_single_delta_prod_eq_apply, ← classical_diagonal_biIntegral_eq_singleIntegral,
      ← hμ, quantumMasterMeasureIcc_integral_prob, ht₂_coe]
  let E₀ : Set (Set.Icc (0 : ℝ) Real.pi → Fin 2) :=
    { g | ∀ j : Fin 2, g (t₂ j) = (![0, 0] : Fin 2 → Fin 2) j }
  let E₁ : Set (Set.Icc (0 : ℝ) Real.pi → Fin 2) :=
    { g | ∀ j : Fin 2, g (t₂ j) = (![1, 0] : Fin 2 → Fin 2) j }
  let E : Set (Set.Icc (0 : ℝ) Real.pi → Fin 2) :=
    { g | ∀ j : Fin 1, g (t₁ j) = (![0] : Fin 1 → Fin 2) j }
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun g hg₀ hg₁ ↦ by
    have h0 := hg₀ 0
    have h1 := hg₁ 0
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : E₀ ∪ E₁ = E := by
    ext g
    simp only [E₀, E₁, E, t₁, t₂, Set.mem_union, Set.mem_ofPred, Fin.forall_fin_two,
      Fin.forall_fin_one, pairOrderEmb_zero, pairOrderEmb_one, singletonOrderEmb_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h01 : g sHalf = 0 ∨ g sHalf = 1 := by
      generalize g sHalf = x; fin_cases x <;> simp
    rcases h01 with hg | hg <;> simp [hg]
  have hadd : μ E₀ + μ E₁ = μ E := by
    rw [← hunion]
    exact (VectorMeasure.of_union hdisj (measurableSet_singleTrajCylinder t₂ ![0, 0])
      (measurableSet_singleTrajCylinder t₂ ![1, 0])).symm
  rw [Fin.sum_univ_two, ← hpair 0, ← hpair 1, ← hsingle] at hne_prob
  exact hne_prob hadd

/-- Joint two-dimensional qubit instantiation of `quantumMasterMeasureIcc` demonstrating:
1. complex Hilbert-space dimension `2`;
2. unit normalization together with purely imaginary cylinder value `i / 4` at `(0, π / 2)` for
   initial state `qubitRhoPlusX`, proving non-positivity of the master complex measure;
3. failure of classical single-trajectory marginal consistency at `(π / 2, π)` and impossibility of
   diagonal single-trajectory representation for initial state `qubitRhoPlus`;
4. exact single-time evaluation `(1 + cos(ω T)) / 2` on `[0, T]` (`0 ≤ T`) and non-convergence as
   `T → ∞` for every `ω ≠ 0`, obstructing an unrestricted `[0, ∞)` master measure. -/
theorem qubit_quantumMasterMeasure_nonclassical_and_no_infinite_horizon {ω : ℝ} (hω : ω ≠ 0) :
    let sZero : Set.Icc (0 : ℝ) Real.pi := ⟨0, le_rfl, Real.pi_pos.le⟩
    let sHalf : Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.pi / 2, div_nonneg Real.pi_pos.le zero_le_two, by linarith [Real.pi_pos]⟩
    let sPi : Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
    let h0Half : sZero < sHalf := Subtype.mk_lt_mk.mpr (half_pos Real.pi_pos)
    let hHalfPi : sHalf < sPi := Subtype.mk_lt_mk.mpr (by linarith [Real.pi_pos])
    let 𝒬X := quantumMasterMeasureIcc (continuous_qubitHamiltonian 1)
      (isSelfAdjoint_qubitHamiltonian 1) isDensityOperator_qubitRhoPlusX
      isProjectiveMeasurement_qubitPauliZPVM Real.pi_pos.le
    let 𝒬Z := quantumMasterMeasureIcc (continuous_qubitHamiltonian 1)
      (isSelfAdjoint_qubitHamiltonian 1) isDensityOperator_qubitRhoPlus
      isProjectiveMeasurement_qubitPauliZPVM Real.pi_pos.le
    Module.finrank ℂ QubitHilbert = 2 ∧
      𝒬X Set.univ = 1 ∧
      𝒬X { p | ∀ j : Fin 2,
          p.1 (pairOrderEmb h0Half j) = (![0, 0] : Fin 2 → Fin 2) j ∧
            p.2 (pairOrderEmb h0Half j) = (![1, 0] : Fin 2 → Fin 2) j } = Complex.I / 4 ∧
      ¬ IsPositiveComplexMeasure 𝒬X ∧
      𝒬Z { p | ∀ j : Fin 1,
          p.1 (singletonOrderEmb sPi j) = (![0] : Fin 1 → Fin 2) j ∧
            p.2 (singletonOrderEmb sPi j) = (![0] : Fin 1 → Fin 2) j } = 0 ∧
      (∑ a : Fin 2, 𝒬Z { p | ∀ j : Fin 2,
          p.1 (pairOrderEmb hHalfPi j) = (![a, 0] : Fin 2 → Fin 2) j ∧
            p.2 (pairOrderEmb hHalfPi j) = (![a, 0] : Fin 2 → Fin 2) j }) = (1 / 2 : ℂ) ∧
      (¬ ∃ μ : ComplexMeasure (Set.Icc (0 : ℝ) Real.pi → Fin 2), 𝒬Z = μ.map (fun g ↦ (g, g))) ∧
      (∀ (T : ℝ) (hT : 0 ≤ T),
        (quantumMasterMeasureIcc (continuous_qubitHamiltonian ω)
          (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
          isProjectiveMeasurement_qubitPauliZPVM hT)
          { p | ∀ j : Fin 1,
            p.1 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 ∧
              p.2 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 } =
          (((1 + Real.cos (ω * T)) / 2 : ℝ) : ℂ)) ∧
      ¬ ∃ L : ℂ, Filter.Tendsto
        (fun T : ℝ ↦
          if hT : 0 ≤ T then
            (quantumMasterMeasureIcc (continuous_qubitHamiltonian ω)
              (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
              isProjectiveMeasurement_qubitPauliZPVM hT)
              { p | ∀ j : Fin 1,
                p.1 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 ∧
                  p.2 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 }
          else 0)
        Filter.atTop (nhds L) := by
  intro sZero sHalf sPi h0Half hHalfPi 𝒬X 𝒬Z
  have h0Half_coe : (fun j : Fin 2 ↦ (pairOrderEmb h0Half j : ℝ)) = ![0, Real.pi / 2] := by
    ext j; fin_cases j <;> rfl
  have hHalfPi_coe : (fun j : Fin 2 ↦ (pairOrderEmb hHalfPi j : ℝ)) =
      ![Real.pi / 2, Real.pi] := by
    ext j; fin_cases j <;> rfl
  have hsPi_coe : (fun j : Fin 1 ↦ (singletonOrderEmb sPi j : ℝ)) = ![Real.pi] := by
    ext j; fin_cases j; rfl
  have hcyl_I :
      𝒬X { p | ∀ j : Fin 2,
          p.1 (pairOrderEmb h0Half j) = (![0, 0] : Fin 2 → Fin 2) j ∧
            p.2 (pairOrderEmb h0Half j) = (![1, 0] : Fin 2 → Fin 2) j } = Complex.I / 4 := by
    rw [quantumMasterMeasureIcc_cylinder, h0Half_coe]
    exact qubit_twoTime_biProb_eq_I_div_four
  have hnot_pos : ¬ IsPositiveComplexMeasure 𝒬X := fun hpos ↦ by
    have him0 := (isPositiveComplexMeasure_iff_re_im.mp hpos _
      (measurableSet_pairTrajCylinder (pairOrderEmb h0Half) ![0, 0] ![1, 0])).2
    rw [hcyl_I] at him0
    norm_num [Complex.div_im] at him0
  obtain ⟨hprob1, hprob2, _⟩ := qubit_twoTime_kolmogorov_inconsistent
  have hZ1 : 𝒬Z { p | ∀ j : Fin 1,
      p.1 (singletonOrderEmb sPi j) = (![0] : Fin 1 → Fin 2) j ∧
        p.2 (singletonOrderEmb sPi j) = (![0] : Fin 1 → Fin 2) j } = 0 := by
    rw [quantumMasterMeasureIcc_cylinder_diag, hsPi_coe, hprob1]
  have hZ2 : (∑ a : Fin 2, 𝒬Z { p | ∀ j : Fin 2,
      p.1 (pairOrderEmb hHalfPi j) = (![a, 0] : Fin 2 → Fin 2) j ∧
        p.2 (pairOrderEmb hHalfPi j) = (![a, 0] : Fin 2 → Fin 2) j }) = (1 / 2 : ℂ) := by
    rw [← hprob2]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [quantumMasterMeasureIcc_cylinder_diag, hHalfPi_coe]
  have hsingleT : ∀ (T : ℝ) (hT : 0 ≤ T),
      (quantumMasterMeasureIcc (continuous_qubitHamiltonian ω)
        (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
        isProjectiveMeasurement_qubitPauliZPVM hT)
        { p | ∀ j : Fin 1,
          p.1 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 ∧
            p.2 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 } =
        (((1 + Real.cos (ω * T)) / 2 : ℝ) : ℂ) := fun T hT ↦ by
    have hcoeT :
        (fun j : Fin 1 ↦ (singletonOrderEmb (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) j : ℝ)) =
          ![T] := by
      ext j; fin_cases j; rfl
    have h0vec : (fun _ : Fin 1 ↦ (0 : Fin 2)) = ![0] := by ext j; fin_cases j; rfl
    change (quantumMasterMeasureIcc (continuous_qubitHamiltonian ω)
        (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
        isProjectiveMeasurement_qubitPauliZPVM hT)
        { p | ∀ j : Fin 1,
          p.1 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = (fun _ ↦ 0) j ∧
            p.2 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = (fun _ ↦ 0) j } = _
    rw [quantumMasterMeasureIcc_cylinder, hcoeT, h0vec, qubit_singleTime_biProb_plus]
  have hno_lim : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun T : ℝ ↦
        if hT : 0 ≤ T then
          (quantumMasterMeasureIcc (continuous_qubitHamiltonian ω)
            (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
            isProjectiveMeasurement_qubitPauliZPVM hT)
            { p | ∀ j : Fin 1,
              p.1 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 ∧
                p.2 (singletonOrderEmb ⟨T, hT, le_rfl⟩ j) = 0 }
        else 0)
      Filter.atTop (nhds L) := by
    rintro ⟨L, hL⟩
    refine qubit_singleTime_biProb_not_tendsto_atTop hω 0 ⟨L, hL.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    simp only [hT, ↓reduceDIte]
    rw [hsingleT T hT, qubit_singleTime_biProb_plus]
  exact ⟨finrank_qubitHilbert,
    quantumMasterMeasureIcc_univ_eq_one _ _ _ _ _,
    hcyl_I, hnot_pos, hZ1, hZ2, qubit_quantumMasterMeasure_not_map_diag, hsingleT, hno_lim⟩

end QubitMasterMeasureInstantiation

end Papers.arxiv_2402_01218
