module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01218.BiProbabilityExtension
public import Papers.arxiv_2402_01218.MultiObservableBiProb
public import Papers.arxiv_2402_01218.QubitAndCombs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unitary Path Master Bi-Measure Extension and Multi-Observable Reconstruction

This module formalizes the exponential `ℓ¹` growth of multi-observable bi-probabilities for
non-commuting observables, the smooth unitary-path generic bi-probability family and its path-length
uniform `ℓ¹` bound, the Kolmogorov extension of path-indexed generic bi-probabilities to a unique
master complex bi-measure, smooth unitary interpolation and path stitching, and the reconstruction
of arbitrary multi-observable quantum bi-probabilities from a path master bi-measure in Lonigro,
Sakuldee, Cywiński, Chruściński, and Szańkowski (`arXiv:2402.01218v1`).

## Main declarations

- **Zero-Hamiltonian multi-observable bound and qubit exponential `ℓ¹` growth**:
  `biProbL1Norm_multiObs_zero_ham_le_sq`, `qubitKetMinusX`, `qubitPauliXBasis`, `qubitPauliXPVM`,
  `qubitAlternatingPVM`, `biProbL1Norm_multiObs_qubitAlternatingPVM`, and
  `biProbL1Norm_multiObs_qubit_mub_unbounded`.
- **Unitary paths, path length, and uniform `ℓ¹` bound**: `unitaryPath`, `unitaryPathLength`,
  `unitaryPath_mem_unitary`, `hasDerivAt_unitaryPath`, `norm_deriv_unitaryPath_eq`,
  `integral_norm_deriv_unitaryPath_eq_length`, `norm_inner_unitaryPath_le_integral_of_ne`,
  `sum_norm_inner_unitaryPath_le_exp`, `biProbL1Norm_genericBiProb_unitaryPath_le_endpoints`,
  `biProbL1Norm_genericBiProb_unitaryPath_le`, `sSup_biProbL1Norm_genericBiProb_unitaryPath_le`,
  and `biProbL1Norm_genericBiProb_unitaryPath_extendIcc_le`.
- **Master complex bi-measure along a unitary path**: `unitaryPathGenericFamily`,
  `isBiConsistentFamily_unitaryPathGenericFamily`,
  `isUniformlyBoundedBiProbFamily_unitaryPathGenericFamily`,
  `unitaryPath_genericBiProb_extension`, `unitaryPath_genericBiProb_extension_integral`,
  `unitaryPath_genericBiProb_extension_univ_eq`, and
  `unitaryPath_genericBiProb_extension_variation_le`.
- **Unitary interpolation, path stitching, and multi-observable reconstruction**:
  `unitaryBump`, `exists_selfAdjoint_generator_of_unitary`,
  `exists_unitaryPath_interpolating_tuple`, `exists_stitched_unitaryPath_two`, and
  `exists_masterBiMeasure_reconstructing_multiObsQuantumBiProb`.

## Source correspondence

- Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
- Multi-observable zero-Hamiltonian overlap bound and mutually-unbiased-basis exponential growth
  violating uniform boundedness (`\label{subsec:multiple_observables}`, `manuscript.tex:716-721`)
  ↔ `biProbL1Norm_multiObs_zero_ham_le_sq`, `biProbL1Norm_multiObs_qubitAlternatingPVM`,
  `biProbL1Norm_multiObs_qubit_mub_unbounded`.
- Unitary paths, path length, and uniform `ℓ¹` bound (`manuscript.tex:739-760`, Eqs. 4.12–4.15)
  ↔ `unitaryPath`, `unitaryPathLength`, `unitaryPath_mem_unitary`, `hasDerivAt_unitaryPath`,
  `norm_deriv_unitaryPath_eq`, `integral_norm_deriv_unitaryPath_eq_length`,
  `biProbL1Norm_genericBiProb_unitaryPath_le`, `sSup_biProbL1Norm_genericBiProb_unitaryPath_le`,
  `biProbL1Norm_genericBiProb_unitaryPath_extendIcc_le`.
- Master complex bi-measure extending path generic bi-probabilities (`manuscript.tex:760-770`,
  Eqs. 4.16–4.17) ↔ `unitaryPathGenericFamily`, `isBiConsistentFamily_unitaryPathGenericFamily`,
  `isUniformlyBoundedBiProbFamily_unitaryPathGenericFamily`,
  `unitaryPath_genericBiProb_extension`, `unitaryPath_genericBiProb_extension_integral`,
  `unitaryPath_genericBiProb_extension_univ_eq`,
  `unitaryPath_genericBiProb_extension_variation_le`.
- Unitary tuple interpolation, path stitching, and multi-observable master bi-measure
  reconstruction (`manuscript.tex:771-773`) ↔ `exists_selfAdjoint_generator_of_unitary`,
  `exists_unitaryPath_interpolating_tuple`, `exists_stitched_unitaryPath_two`,
  `exists_masterBiMeasure_reconstructing_multiObsQuantumBiProb`.

## Formalization Notes

None.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open MeasureTheory Set
open scoped InnerProductSpace ComplexOrder

/-! ### Zero-Hamiltonian overlap bound and qubit exponential `ℓ¹` growth -/

section MultiObsExponentialGrowth

private lemma unitaryPropagator_zero_ham {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (t t' : ℝ) :
    unitaryPropagator (0 : ℝ → (H →L[ℂ] H)) t t' = 1 := by
  rw [unitaryPropagator_def]
  have hfun : (fun s : ℝ ↦ (-Complex.I) • (0 : ℝ → (H →L[ℂ] H)) s) = fun _ ↦ 0 :=
    funext fun _ ↦ smul_zero _
  rw [hfun, TauCeti.linearPropagator_const, smul_zero, NormedSpace.exp_zero]

/-- Zero-Hamiltonian specialization of the multi-observable basis-overlap `ℓ¹` bound, expressing
the upper bound purely in terms of static eigenbasis transition overlaps. -/
theorem biProbL1Norm_multiObs_zero_ham_le_sq {H ι Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] [Fintype Ω]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ}
    {U_ρ : H →L[ℂ] H} (hU_ρ : U_ρ ∈ unitary (H →L[ℂ] H))
    {ρ_eig : ι → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ_eig k)
    {ρ : H →ₗ[ℂ] H} (hρ_eq : ρ = ∑ k : ι, (ρ_eig k : ℂ) • genericProj b U_ρ k)
    {U_F : Fin n → (H →L[ℂ] H)} (hU_F : ∀ j, U_F j ∈ unitary (H →L[ℂ] H))
    (eig : Fin n → ι → Ω) {P : Fin n → Ω →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, P j = Finsupp.mapDomain (eig j)
      (Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U_F j) k))
    (t : Fin n → ℝ) :
    let U_ext : Fin (n + 1) → (H →L[ℂ] H) := Fin.cons U_ρ U_F
    biProbL1Norm (multiObsQuantumBiProb (0 : ℝ → (H →L[ℂ] H)) ρ P t) ≤
      (∑ k : Fin (n + 1) → ι, Real.sqrt (ρ_eig (k 0)) *
        ∏ j : Fin n,
          ‖⟪b (k j.succ), (star (U_ext j.succ) * U_ext j.castSucc) (b (k j.castSucc))⟫_ℂ‖) ^ 2 :=
  by
  intro U_ext
  simpa [U_ext, unitaryPropagator_zero_ham] using
    biProbL1Norm_multiObsQuantumBiProb_le_sq b (ham := (0 : ℝ → (H →L[ℂ] H)))
      continuous_const (fun _ ↦ IsSelfAdjoint.zero _) hU_ρ hρ_nonneg hρ_eq hU_F eig hP t

/-- Antisymmetric superposition state `(|0⟩ - |1⟩) / √2` on `QubitHilbert`. -/
def qubitKetMinusX : QubitHilbert := ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKetPlus - qubitKetMinus)

/-- Unapplied definitional unfolding of `qubitKetMinusX`. -/
theorem qubitKetMinusX_def :
    qubitKetMinusX = ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKetPlus - qubitKetMinus) := by rfl

/-- Coordinate evaluation of `qubitKetMinusX`. -/
@[simp] theorem qubitKetMinusX_apply (i : Fin 2) :
    qubitKetMinusX i = if i = 0 then (Real.sqrt 2 : ℂ)⁻¹ else -((Real.sqrt 2 : ℂ)⁻¹) := by
  fin_cases i <;> simp [qubitKetMinusX_def]

/-- Unit-norm property of `qubitKetMinusX`. -/
@[simp] theorem norm_qubitKetMinusX : ‖qubitKetMinusX‖ = 1 := by
  have h10 : ⟪qubitKetMinus, qubitKetPlus⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_qubitKetPlus_qubitKetMinus, map_zero]
  have hsq : ‖qubitKetPlus - qubitKetMinus‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      inner_qubitKetPlus_qubitKetMinus, h10]
    simp [inner_self_eq_norm_sq_to_K]; norm_num
  rw [qubitKetMinusX_def, norm_smul, ← Real.sqrt_sq (norm_nonneg (qubitKetPlus - qubitKetMinus)),
    hsq, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Orthogonality of `qubitKetPlusX` and `qubitKetMinusX`. -/
@[simp] theorem inner_qubitKetPlusX_qubitKetMinusX : ⟪qubitKetPlusX, qubitKetMinusX⟫_ℂ = 0 := by
  have h10 : ⟪qubitKetMinus, qubitKetPlus⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_qubitKetPlus_qubitKetMinus, map_zero]
  rw [qubitKetPlusX_def, qubitKetMinusX_def, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_right, inner_sub_right, inner_qubitKetPlus_qubitKetMinus, h10]
  simp [inner_self_eq_norm_sq_to_K]

private lemma orthonormal_qubitPauliXVec :
    Orthonormal ℂ (fun i : Fin 2 ↦ if i = 0 then qubitKetPlusX else qubitKetMinusX) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp
  · simpa using (inner_conj_symm qubitKetMinusX qubitKetPlusX).symm.trans (by simp)
  · exact absurd rfl hij

/-- Orthonormal eigenbasis `{|+⟩, |-⟩}` of the Pauli-`x` observable on `QubitHilbert`. -/
def qubitPauliXBasis : OrthonormalBasis (Fin 2) ℂ QubitHilbert :=
  OrthonormalBasis.mk orthonormal_qubitPauliXVec <| by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card orthonormal_qubitPauliXVec.linearIndependent, finrank_qubitHilbert]
    simp

/-- Unapplied definitional unfolding of `qubitPauliXBasis`. -/
theorem qubitPauliXBasis_def :
    (qubitPauliXBasis : Fin 2 → QubitHilbert) =
      fun i ↦ if i = 0 then qubitKetPlusX else qubitKetMinusX := by
  ext i k; simp [qubitPauliXBasis]

/-- Basis-vector evaluation of `qubitPauliXBasis`. -/
@[simp] theorem qubitPauliXBasis_apply (i : Fin 2) :
    qubitPauliXBasis i = if i = 0 then qubitKetPlusX else qubitKetMinusX := by
  simp [qubitPauliXBasis]

/-- Projective measurement of the Pauli-`x` observable on `QubitHilbert` in `{|+⟩, |-⟩}`. -/
def qubitPauliXPVM : Fin 2 →₀ (QubitHilbert →ₗ[ℂ] QubitHilbert) := rankOnePVM qubitPauliXBasis

/-- Unapplied definitional unfolding of `qubitPauliXPVM`. -/
theorem qubitPauliXPVM_def : qubitPauliXPVM = rankOnePVM qubitPauliXBasis := by rfl

/-- Evaluation of `qubitPauliXPVM` at outcome `i : Fin 2`. -/
@[simp] theorem qubitPauliXPVM_apply (i : Fin 2) :
    qubitPauliXPVM i =
      (InnerProductSpace.rankOne ℂ (qubitPauliXBasis i) (qubitPauliXBasis i) :
        QubitHilbert →ₗ[ℂ] QubitHilbert) := by rfl

/-- `qubitPauliXPVM` is a projective measurement on `QubitHilbert`. -/
theorem isProjectiveMeasurement_qubitPauliXPVM :
    QuantumInformation.IsProjectiveMeasurement qubitPauliXPVM :=
  isProjectiveMeasurement_rankOnePVM qubitPauliXBasis

/-- Alternating sequence of Pauli-`x` and Pauli-`z` projective measurements on `QubitHilbert` of
length `m + 1`, starting with `qubitPauliXPVM` at index `0`. -/
def qubitAlternatingPVM (m : ℕ) (j : Fin (m + 1)) : Fin 2 →₀ (QubitHilbert →ₗ[ℂ] QubitHilbert) :=
  if j.val % 2 = 0 then qubitPauliXPVM else qubitPauliZPVM

/-- Unapplied definitional unfolding of `qubitAlternatingPVM`. -/
theorem qubitAlternatingPVM_def (m : ℕ) :
    qubitAlternatingPVM m =
      fun j : Fin (m + 1) ↦ if j.val % 2 = 0 then qubitPauliXPVM else qubitPauliZPVM := by rfl

/-- Evaluation of `qubitAlternatingPVM` at step `j`. -/
@[simp] theorem qubitAlternatingPVM_apply (m : ℕ) (j : Fin (m + 1)) :
    qubitAlternatingPVM m j = if j.val % 2 = 0 then qubitPauliXPVM else qubitPauliZPVM := by rfl

/-- Every step of `qubitAlternatingPVM` is a projective measurement. -/
theorem isProjectiveMeasurement_qubitAlternatingPVM (m : ℕ) (j : Fin (m + 1)) :
    QuantumInformation.IsProjectiveMeasurement (qubitAlternatingPVM m j) := by
  rw [qubitAlternatingPVM_apply]; split_ifs
  · exact isProjectiveMeasurement_qubitPauliXPVM
  · exact isProjectiveMeasurement_qubitPauliZPVM

/-- Every step of `qubitAlternatingPVM` belongs to `{qubitPauliZPVM, qubitPauliXPVM}`. -/
theorem qubitAlternatingPVM_mem_pair (m : ℕ) (j : Fin (m + 1)) :
    qubitAlternatingPVM m j = qubitPauliZPVM ∨ qubitAlternatingPVM m j = qubitPauliXPVM := by
  rw [qubitAlternatingPVM_apply]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private def qubitAltBasis (r : ℕ) : OrthonormalBasis (Fin 2) ℂ QubitHilbert :=
  if r % 2 = 0 then qubitPauliXBasis else EuclideanSpace.basisFun (Fin 2) ℂ

private lemma qubitAlternatingPVM_eq_rankOne (m : ℕ) (j : Fin (m + 1)) (t : ℝ) (a : Fin 2) :
    evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert)) (qubitAlternatingPVM m j) t a =
      (InnerProductSpace.rankOne ℂ (qubitAltBasis j.val a) (qubitAltBasis j.val a) :
        QubitHilbert →ₗ[ℂ] QubitHilbert) := by
  rw [evolvedProj_apply, unitaryPropagator_zero_ham, unitaryPropagator_zero_ham]
  simp only [ContinuousLinearMap.toLinearMap_one, one_mul, mul_one, qubitAlternatingPVM_apply,
    qubitAltBasis]
  split_ifs
  · exact qubitPauliXPVM_apply a
  · exact qubitPauliZPVM_apply a

private lemma norm_inner_qubitPauliXBasis_basisFun (a b : Fin 2) :
    ‖⟪qubitPauliXBasis a, EuclideanSpace.basisFun (Fin 2) ℂ b⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
  have h10 : ⟪qubitKetMinus, qubitKetPlus⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_qubitKetPlus_qubitKetMinus, map_zero]
  have hb :
      EuclideanSpace.basisFun (Fin 2) ℂ b = if b = 0 then qubitKetPlus else qubitKetMinus := by
    fin_cases b <;> ext k <;> simp [EuclideanSpace.basisFun_apply]
  rw [hb, qubitPauliXBasis_apply]
  fin_cases a <;> fin_cases b <;>
    simp [qubitKetPlusX_def, qubitKetMinusX_def, inner_smul_left, inner_add_left, inner_sub_left,
      inner_self_eq_norm_sq_to_K, h10, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

private lemma norm_inner_qubitAltBasis_succ (r : ℕ) (a b : Fin 2) :
    ‖⟪qubitAltBasis (r + 1) a, qubitAltBasis r b⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
  dsimp only [qubitAltBasis]
  split_ifs with hr1 hr
  · omega
  · exact norm_inner_qubitPauliXBasis_basisFun a b
  · rw [← RCLike.norm_conj, inner_conj_symm]
    exact norm_inner_qubitPauliXBasis_basisFun b a
  · omega

private lemma leftOrderedFinProd_qubitAlt_apply :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (f : Fin (m + 1) → Fin 2),
      ∃ c : ℂ, ‖c‖ = ((Real.sqrt 2)⁻¹) ^ (m + 1) ∧
        leftOrderedFinProd (fun j ↦
            evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
              (qubitAlternatingPVM m j) (t j) (f j)) qubitKetPlus =
          c • qubitAltBasis m (f (Fin.last m))
  | 0, t, f => by
    refine ⟨⟪qubitAltBasis 0 (f 0), qubitKetPlus⟫_ℂ, ?_, ?_⟩
    · have hkp : qubitKetPlus = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
        ext k; simp [EuclideanSpace.basisFun_apply]
      rw [pow_one, hkp]
      simpa [qubitAltBasis] using norm_inner_qubitPauliXBasis_basisFun (f 0) 0
    · rw [leftOrderedFinProd_succ, leftOrderedFinProd_zero, mul_one,
        qubitAlternatingPVM_eq_rankOne]
      rfl
  | m + 1, t, f => by
    have hcomp :
        ((fun j ↦ evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
            (qubitAlternatingPVM (m + 1) j) (t j) (f j)) ∘ Fin.castSucc) =
          fun i ↦ evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
            (qubitAlternatingPVM m i) ((t ∘ Fin.castSucc) i) ((f ∘ Fin.castSucc) i) := by
      funext i; simp [qubitAlternatingPVM_apply]
    obtain ⟨c₀, hc₀_norm, hc₀_eq⟩ :=
      leftOrderedFinProd_qubitAlt_apply m (t ∘ Fin.castSucc) (f ∘ Fin.castSucc)
    let α : ℂ := ⟪qubitAltBasis (m + 1) (f (Fin.last (m + 1))),
      qubitAltBasis m (f (Fin.castSucc (Fin.last m)))⟫_ℂ
    refine ⟨c₀ * α, ?_, ?_⟩
    · rw [norm_mul, hc₀_norm, norm_inner_qubitAltBasis_succ m, ← pow_succ]
    · rw [leftOrderedFinProd_succ, mul_apply_eq_comp, hcomp, hc₀_eq,
        qubitAlternatingPVM_eq_rankOne]
      simp [InnerProductSpace.rankOne_apply, smul_smul, α]

/-- Exact exponential `ℓ¹` norm `2 ^ m` of `m + 1` alternating Pauli-`x` and Pauli-`z`
measurements on `QubitHilbert` starting from `qubitRhoPlus` under zero Hamiltonian. -/
theorem biProbL1Norm_multiObs_qubitAlternatingPVM (m : ℕ) (t : Fin (m + 1) → ℝ) :
    biProbL1Norm (multiObsQuantumBiProb (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
        qubitRhoPlus (qubitAlternatingPVM m) t) = (2 : ℝ) ^ m := by
  have hterm : ∀ fPlus fMinus : Fin (m + 1) → Fin 2,
      ‖multiObsQuantumBiProb (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
          qubitRhoPlus (qubitAlternatingPVM m) t fPlus fMinus‖ =
        if fPlus (Fin.last m) = fMinus (Fin.last m) then (2⁻¹ : ℝ) ^ (m + 1) else 0 := by
    intro fPlus fMinus
    let L : (Fin (m + 1) → Fin 2) → (QubitHilbert →ₗ[ℂ] QubitHilbert) := fun f ↦
      leftOrderedFinProd (fun j ↦
        evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
          (qubitAlternatingPVM m j) (t j) (f j))
    let R : QubitHilbert →ₗ[ℂ] QubitHilbert :=
      rightOrderedFinProd (fun j ↦
        evolvedProj (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
          (qubitAlternatingPVM m j) (t j) (fMinus j))
    have hstarR : star R = L fMinus :=
      star_rightOrderedFinProd_of_isSelfAdjoint fun j ↦
        ((isProjectiveMeasurement_evolvedProj continuous_const (fun _ ↦ IsSelfAdjoint.zero _)
          (isProjectiveMeasurement_qubitAlternatingPVM m j) (t j)).isStarProjection
          (fMinus j)).isSelfAdjoint
    have htr :
        multiObsQuantumBiProb (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert))
            qubitRhoPlus (qubitAlternatingPVM m) t fPlus fMinus =
          ⟪L fMinus qubitKetPlus, L fPlus qubitKetPlus⟫_ℂ := by
      rw [multiObsQuantumBiProb_apply, qubitRhoPlus_def]
      change LinearMap.trace ℂ QubitHilbert
        (L fPlus * (InnerProductSpace.rankOne ℂ qubitKetPlus qubitKetPlus : _) * R) = _
      rw [LinearMap.trace_mul_comm, ← mul_assoc, QuantumInformation.trace_mul_rankOne_self,
        mul_apply_eq_comp, ← LinearMap.adjoint_inner_left R (L fPlus qubitKetPlus) qubitKetPlus,
        ← LinearMap.star_eq_adjoint, hstarR]
    obtain ⟨cP, hcP_norm, hcP_eq⟩ := leftOrderedFinProd_qubitAlt_apply m t fPlus
    obtain ⟨cM, hcM_norm, hcM_eq⟩ := leftOrderedFinProd_qubitAlt_apply m t fMinus
    rw [htr, hcM_eq, hcP_eq, inner_smul_left, inner_smul_right]
    split_ifs with heq
    · have h1 :
          ⟪qubitAltBasis m (fMinus (Fin.last m)), qubitAltBasis m (fMinus (Fin.last m))⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, (qubitAltBasis m).orthonormal.1]; simp
      have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [heq, h1, mul_one, norm_mul, RCLike.norm_conj, hcM_norm, hcP_norm, ← mul_pow, hsq]
    · rw [(qubitAltBasis m).orthonormal.2 (Ne.symm heq), mul_zero, mul_zero, norm_zero]
  rw [biProbL1Norm_def]; simp_rw [hterm]
  have hinner_sum : ∀ fPlus : Fin (m + 1) → Fin 2,
      ∑ fMinus : Fin (m + 1) → Fin 2,
          (if fPlus (Fin.last m) = fMinus (Fin.last m) then (2⁻¹ : ℝ) ^ (m + 1) else 0) =
        (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ (m + 1) := fun fPlus ↦ by
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 2))
      (fun p ↦ if fPlus (Fin.last m) = p.1 then (2⁻¹ : ℝ) ^ (m + 1) else 0)
      (fun fMinus ↦ if fPlus (Fin.last m) = fMinus (Fin.last m) then (2⁻¹ : ℝ) ^ (m + 1) else 0)
      (fun p ↦ by simp), Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]
  simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ (m + 1))
      = ((2 : ℝ) * 2⁻¹) ^ (m + 1) * (2 : ℝ) ^ m := by rw [mul_pow]; ring
    _ = (2 : ℝ) ^ m := by norm_num

/-- Non-uniform boundedness of multi-observable quantum bi-probabilities on `[0, 1]`: for the
pair of non-commuting Pauli-`z` and Pauli-`x` projective measurements on `QubitHilbert` at zero
Hamiltonian, the `ℓ¹` norms over strictly increasing time tuples in `[0, 1]` are unbounded
above. -/
theorem biProbL1Norm_multiObs_qubit_mub_unbounded :
    ¬ BddAbove
      { r : ℝ | ∃ (m : ℕ) (t : Fin (m + 1) ↪o Set.Icc (0 : ℝ) 1)
          (P : Fin (m + 1) → Fin 2 →₀ (QubitHilbert →ₗ[ℂ] QubitHilbert)),
          (∀ j, P j = qubitPauliZPVM ∨ P j = qubitPauliXPVM) ∧
            r = biProbL1Norm (multiObsQuantumBiProb
              (0 : ℝ → (QubitHilbert →L[ℂ] QubitHilbert)) qubitRhoPlus P (fun j ↦ (t j : ℝ))) } :=
  by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let t : Fin (m + 1) ↪o Set.Icc (0 : ℝ) 1 :=
    OrderEmbedding.ofStrictMono
      (fun j : Fin (m + 1) ↦ ⟨(j.val : ℝ) / ((m : ℝ) + 1),
        ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
          (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)⟩⟩)
      (fun i j hij ↦ Subtype.mk_lt_mk.mpr <|
        div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity))
  have hle : (2 : ℝ) ^ m ≤ C :=
    hC ⟨m, t, qubitAlternatingPVM m, qubitAlternatingPVM_mem_pair m,
      (biProbL1Norm_multiObs_qubitAlternatingPVM m (fun j ↦ (t j : ℝ))).symm⟩
  have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  linarith

end MultiObsExponentialGrowth

/-! ### Smooth unitary paths, path length, and uniform `ℓ¹` bound -/

section UnitaryPaths

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Smooth path `τ ↦ U_{τ, 0} U₀` in the unitary operators on `H` generated by a time-dependent
operator family `V` starting at `U₀`. -/
def unitaryPath (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H) (τ : ℝ) : H →L[ℂ] H :=
  unitaryPropagator V τ 0 * U₀

/-- Unapplied definitional unfolding of `unitaryPath`. -/
theorem unitaryPath_def (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H) :
    unitaryPath V U₀ = fun τ ↦ unitaryPropagator V τ 0 * U₀ := by rfl

/-- Evaluation of `unitaryPath` at parameter `τ`. -/
@[simp] theorem unitaryPath_apply (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H) (τ : ℝ) :
    unitaryPath V U₀ τ = unitaryPropagator V τ 0 * U₀ := by rfl

/-- Operator-norm path length `∫₀¹ ‖V(τ)‖ dτ` associated with a generator path `V` on `[0, 1]`. -/
def unitaryPathLength (V : ℝ → (H →L[ℂ] H)) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ‖V τ‖

/-- Unapplied definitional unfolding of `unitaryPathLength`. -/
theorem unitaryPathLength_def :
    (unitaryPathLength : (ℝ → (H →L[ℂ] H)) → ℝ) = fun V ↦ ∫ τ in (0 : ℝ)..1, ‖V τ‖ := by rfl

/-- Evaluation of `unitaryPathLength` on a generator path `V`. -/
@[simp] theorem unitaryPathLength_apply (V : ℝ → (H →L[ℂ] H)) :
    unitaryPathLength V = ∫ τ in (0 : ℝ)..1, ‖V τ‖ := by rfl

/-- Nonnegativity of `unitaryPathLength V`. -/
theorem unitaryPathLength_nonneg (V : ℝ → (H →L[ℂ] H)) : 0 ≤ unitaryPathLength V := by
  rw [unitaryPathLength_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

variable [FiniteDimensional ℂ H]

private lemma norm_apply_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  have hu := (Unitary.mem_iff.mp hU).1
  have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    calc
      ⟪U x, U x⟫_ℂ = ⟪x, (star U * U) x⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪x, x⟫_ℂ := by rw [hu]; rfl
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma opNorm_mul_unitary_le (A : H →L[ℂ] H) {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖A * U‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    calc
      ‖(A * U) x‖ = ‖A (U x)‖ := rfl
      _ ≤ ‖A‖ * ‖U x‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [norm_apply_of_mem_unitary hU]

private lemma opNorm_mul_unitary (A : H →L[ℂ] H) {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖A * U‖ = ‖A‖ := by
  refine le_antisymm (opNorm_mul_unitary_le A hU) ?_
  have hstar : star U ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff] at hU ⊢
    simpa using ⟨hU.2, hU.1⟩
  calc
    ‖A‖ = ‖(A * U) * star U‖ := by rw [mul_assoc, (Unitary.mem_iff.mp hU).2, mul_one]
    _ ≤ ‖A * U‖ := opNorm_mul_unitary_le (A * U) hstar

/-- Initial-value identity `unitaryPath V U₀ 0 = U₀` for any continuous generator `V`. -/
theorem unitaryPath_zero {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V) (U₀ : H →L[ℂ] H) :
    unitaryPath V U₀ 0 = U₀ := by
  rw [unitaryPath_apply, unitaryPropagator_self hcont, one_mul]

/-- Propagator transition identity relating `unitaryPath` at two parameter values. -/
theorem unitaryPath_eq_mul {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V) (U₀ : H →L[ℂ] H)
    (τ₂ τ₁ : ℝ) :
    unitaryPath V U₀ τ₂ = unitaryPropagator V τ₂ τ₁ * unitaryPath V U₀ τ₁ := by
  rw [unitaryPath_apply, unitaryPath_apply, ← mul_assoc, unitaryPropagator_mul hcont]

/-- For a continuous self-adjoint generator `V` and unitary initial operator `U₀`, `unitaryPath`
takes values in `unitary (H →L[ℂ] H)`. -/
theorem unitaryPath_mem_unitary {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) (τ : ℝ) :
    unitaryPath V U₀ τ ∈ unitary (H →L[ℂ] H) :=
  Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hcont hsa τ 0) hU₀

/-- Differential equation `d/dτ γ(τ) = (-i V(τ)) γ(τ)` satisfied by `unitaryPath V U₀`. -/
theorem hasDerivAt_unitaryPath {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (U₀ : H →L[ℂ] H) (τ : ℝ) :
    HasDerivAt (unitaryPath V U₀) (((-Complex.I) • V τ) * unitaryPath V U₀ τ) τ := by
  rw [unitaryPath_def]
  have h := (hasDerivAt_unitaryPropagator_left hcont τ 0).mul_const U₀
  rwa [mul_assoc, ← unitaryPath_apply] at h

/-- Explicit formula for `deriv (unitaryPath V U₀) τ`. -/
theorem deriv_unitaryPath {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (U₀ : H →L[ℂ] H) (τ : ℝ) :
    deriv (unitaryPath V U₀) τ = ((-Complex.I) • V τ) * unitaryPath V U₀ τ :=
  (hasDerivAt_unitaryPath hcont U₀ τ).deriv

/-- Pointwise operator-norm equality `‖d/dτ γ(τ)‖ = ‖V(τ)‖` along a unitary path. -/
theorem norm_deriv_unitaryPath_eq {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) (τ : ℝ) :
    ‖deriv (unitaryPath V U₀) τ‖ = ‖V τ‖ := by
  rw [deriv_unitaryPath hcont, opNorm_mul_unitary _ (unitaryPath_mem_unitary hcont hsa hU₀ τ),
    norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- Equality between the arc-length integral `∫₀¹ ‖γ'(τ)‖ dτ` and `unitaryPathLength V`. -/
theorem integral_norm_deriv_unitaryPath_eq_length {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    (∫ τ in (0 : ℝ)..1, ‖deriv (unitaryPath V U₀) τ‖) = unitaryPathLength V := by
  rw [unitaryPathLength_apply]
  exact intervalIntegral.integral_congr fun τ _ ↦ norm_deriv_unitaryPath_eq hcont hsa hU₀ τ

/-- Modulus bound `≤ 1` on every basis transition overlap along a unitary path. -/
theorem norm_inner_unitaryPath_le_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V) (hsa : ∀ s, IsSelfAdjoint (V s))
    {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) (τ₁ τ₂ : ℝ) (k' k : ι) :
    ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖ ≤ 1 := by
  have hinner :
      ⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ =
        ⟪unitaryPath V U₀ τ₂ (b k'), unitaryPath V U₀ τ₁ (b k)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hinner]
  calc
    ‖⟪unitaryPath V U₀ τ₂ (b k'), unitaryPath V U₀ τ₁ (b k)⟫_ℂ‖
      ≤ ‖unitaryPath V U₀ τ₂ (b k')‖ * ‖unitaryPath V U₀ τ₁ (b k)‖ := norm_inner_le_norm _ _
    _ = 1 := by
      rw [norm_apply_of_mem_unitary (unitaryPath_mem_unitary hcont hsa hU₀ τ₂),
        norm_apply_of_mem_unitary (unitaryPath_mem_unitary hcont hsa hU₀ τ₁),
        b.orthonormal.1 k', b.orthonormal.1 k, mul_one]

/-- Off-diagonal transition-amplitude bound along a unitary path: for `τ₁ ≤ τ₂` and `k' ≠ k`,
`‖⟪b k', (γ(τ₂)* γ(τ₁)) (b k)⟫‖ ≤ ∫_{τ₁}^{τ₂} ‖V(s)‖ ds`. -/
theorem norm_inner_unitaryPath_le_integral_of_ne {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {τ₁ τ₂ : ℝ} (hle : τ₁ ≤ τ₂) {k' k : ι} (hne : k' ≠ k) :
    ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖ ≤
      ∫ s in τ₁..τ₂, ‖V s‖ := by
  let U₁ := unitaryPath V U₀ τ₁
  have hU₁ : U₁ ∈ unitary (H →L[ℂ] H) := unitaryPath_mem_unitary hcont hsa hU₀ τ₁
  have hrew :
      ⟪b k', (star (unitaryPath V U₀ τ₂) * U₁) (b k)⟫_ℂ =
        star ⟪U₁ (b k), unitaryPropagator V τ₂ τ₁ (U₁ (b k'))⟫_ℂ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      unitaryPath_eq_mul hcont U₀ τ₂ τ₁, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, Complex.star_def, inner_conj_symm]
  have horth : ⟪U₁ (b k), U₁ (b k')⟫_ℂ = 0 := by
    calc
      ⟪U₁ (b k), U₁ (b k')⟫_ℂ = ⟪b k, (star U₁ * U₁) (b k')⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪b k, b k'⟫_ℂ := by rw [(Unitary.mem_iff.mp hU₁).1]; rfl
      _ = 0 := b.orthonormal.2 hne.symm
  change ‖⟪b k', (star (unitaryPath V U₀ τ₂) * U₁) (b k)⟫_ℂ‖ ≤ _
  rw [hrew, norm_star]
  exact norm_inner_unitaryPropagator_le_integral_of_orthogonal hcont hsa hle
    ((norm_apply_of_mem_unitary hU₁ _).trans (b.orthonormal.1 k))
    ((norm_apply_of_mem_unitary hU₁ _).trans (b.orthonormal.1 k')) horth

/-- Exponential bound on the `ℓ¹` column sum of transition amplitudes along a unitary path. -/
theorem sum_norm_inner_unitaryPath_le_exp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {τ₁ τ₂ : ℝ} (hle : τ₁ ≤ τ₂) (k : ι) :
    ∑ k' : ι, ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖ ≤
      Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in τ₁..τ₂, ‖V s‖) := by
  classical
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun k' : ι ↦ ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖)
    (Finset.mem_univ k)).symm
  have hdiag := norm_inner_unitaryPath_le_one b hcont hsa hU₀ τ₁ τ₂ k k
  have hoff :
      ∑ k' ∈ Finset.univ.erase k,
          ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖ ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in τ₁..τ₂, ‖V s‖ := by
    calc
      ∑ k' ∈ Finset.univ.erase k,
          ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖
        ≤ ∑ _k' ∈ Finset.univ.erase k, ∫ s in τ₁..τ₂, ‖V s‖ :=
          Finset.sum_le_sum fun k' hk' ↦
            norm_inner_unitaryPath_le_integral_of_ne b hcont hsa hU₀ hle
              (Finset.ne_of_mem_erase hk')
      _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in τ₁..τ₂, ‖V s‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ]
  calc
    ∑ k' : ι, ‖⟪b k', (star (unitaryPath V U₀ τ₂) * unitaryPath V U₀ τ₁) (b k)⟫_ℂ‖
      ≤ 1 + ((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in τ₁..τ₂, ‖V s‖ :=
        hsplit.trans_le (add_le_add hdiag hoff)
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in τ₁..τ₂, ‖V s‖) + 1 := add_comm _ _
    _ ≤ Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in τ₁..τ₂, ‖V s‖) :=
        Real.add_one_le_exp _

private lemma sum_chain_prod_le {ι : Type*} [Fintype ι] :
    ∀ {m : ℕ} (K : Fin m → ι → ι → ℝ) (M : Fin m → ℝ),
      (∀ j k' k, 0 ≤ K j k' k) → (∀ j, 0 ≤ M j) → (∀ j k, ∑ k' : ι, K j k' k ≤ M j) →
      ∑ f : Fin (m + 1) → ι, ∏ j : Fin m, K j (f j.succ) (f j.castSucc) ≤
        (Fintype.card ι : ℝ) * ∏ j : Fin m, M j
  | 0, _, _, _, _, _ => by simp
  | m + 1, K, M, hK, hM, hstep => by
    let e := Fin.snocEquiv (fun _ : Fin (m + 2) ↦ ι)
    rw [← Fintype.sum_equiv e
      (fun p ↦ ∏ j : Fin (m + 1), K j (e p j.succ) (e p j.castSucc))
      (fun f ↦ ∏ j : Fin (m + 1), K j (f j.succ) (f j.castSucc)) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm, Fin.prod_univ_castSucc, ← mul_assoc]
    have hinner : ∀ g : Fin (m + 1) → ι,
        ∑ a : ι, ∏ j : Fin (m + 1), K j (e (a, g) j.succ) (e (a, g) j.castSucc) =
          (∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) *
            ∑ a : ι, K (Fin.last m) a (g (Fin.last m)) := fun g ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      simp only [e, Fin.snocEquiv_apply, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
        Fin.snoc_last]
    simp_rw [hinner]
    calc
      ∑ g : Fin (m + 1) → ι,
          (∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) *
            ∑ a : ι, K (Fin.last m) a (g (Fin.last m))
        ≤ (∑ g : Fin (m + 1) → ι, ∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) *
            M (Fin.last m) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hstep _ _)
            (Finset.prod_nonneg fun _ _ ↦ hK _ _ _)
      _ ≤ ((Fintype.card ι : ℝ) * ∏ j : Fin m, M j.castSucc) * M (Fin.last m) :=
          mul_le_mul_of_nonneg_right
            (sum_chain_prod_le (fun j ↦ K j.castSucc) (fun j ↦ M j.castSucc)
              (fun j ↦ hK j.castSucc) (fun j ↦ hM j.castSucc) (fun j ↦ hstep j.castSucc))
            (hM _)

private lemma sum_intervalIntegral_fin_unitary {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ {m : ℕ} (τ : Fin (m + 1) → ℝ),
      ∑ j : Fin m, ∫ s in (τ j.castSucc)..(τ j.succ), f s =
        ∫ s in (τ 0)..(τ (Fin.last m)), f s
  | 0, _ => by simp
  | m + 1, τ => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_intervalIntegral_fin_unitary hf (τ ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    simp_rw [Fin.succ_castSucc]
    rw [ih, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Endpoint `ℓ¹` bound for generic bi-probabilities evaluated along a monotone parameter tuple
on a unitary path. -/
theorem biProbL1Norm_genericBiProb_unitaryPath_le_endpoints {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) :
    biProbL1Norm (genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j))) ≤
      (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) *
          ∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖) := by
  let U : Fin (n + 1) → (H →L[ℂ] H) := fun j ↦ unitaryPath V U₀ (τ j)
  have hU : ∀ j, U j ∈ unitary (H →L[ℂ] H) := fun j ↦
    unitaryPath_mem_unitary hcont hsa hU₀ (τ j)
  let K : Fin n → ι → ι → ℝ :=
    fun j k' k ↦ ‖⟪b k', (star (U j.succ) * U j.castSucc) (b k)⟫_ℂ‖
  let M : Fin n → ℝ :=
    fun j ↦ Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) *
      ∫ s in (τ j.castSucc)..(τ j.succ), ‖V s‖)
  have hpt : ∀ kPlus kMinus : Fin (n + 1) → ι,
      ‖genericBiProb b U kPlus kMinus‖ ≤
        (∏ j : Fin n, K j (kPlus j.succ) (kPlus j.castSucc)) *
          (∏ j : Fin n, K j (kMinus j.succ) (kMinus j.castSucc)) := fun kPlus kMinus ↦ by
    rw [genericBiProb_eq_prod b hU, norm_mul, norm_mul, norm_prod]
    simp_rw [norm_mul, norm_star, Finset.prod_mul_distrib]
    have hite :
        ‖if kPlus (Fin.last n) = kMinus (Fin.last n) then (1 : ℂ) else 0‖ *
          ‖if kPlus 0 = kMinus 0 then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_right hite
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (one_mul _)
  have hchain :
      ∑ k : Fin (n + 1) → ι, ∏ j : Fin n, K j (k j.succ) (k j.castSucc) ≤
        (Fintype.card ι : ℝ) *
          Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) *
            ∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖) := by
    refine (sum_chain_prod_le K M (fun _ _ _ ↦ norm_nonneg _) (fun _ ↦ Real.exp_nonneg _)
      (fun j k ↦ sum_norm_inner_unitaryPath_le_exp b hcont hsa hU₀
        (hτ (Fin.castSucc_le_succ j)) k)).trans_eq ?_
    simp only [M, ← Real.exp_sum, ← Finset.mul_sum, sum_intervalIntegral_fin_unitary hcont.norm τ]
  have hnn : 0 ≤ ∑ k : Fin (n + 1) → ι, ∏ j : Fin n, K j (k j.succ) (k j.castSucc) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    biProbL1Norm (genericBiProb b U)
      ≤ ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
          (∏ j : Fin n, K j (kPlus j.succ) (kPlus j.castSucc)) *
            (∏ j : Fin n, K j (kMinus j.succ) (kMinus j.castSucc)) := by
        rw [biProbL1Norm_def]
        exact Finset.sum_le_sum fun kP _ ↦ Finset.sum_le_sum fun kM _ ↦ hpt kP kM
    _ = (∑ k : Fin (n + 1) → ι, ∏ j : Fin n, K j (k j.succ) (k j.castSucc)) *
          (∑ k : Fin (n + 1) → ι, ∏ j : Fin n, K j (k j.succ) (k j.castSucc)) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ ((Fintype.card ι : ℝ) *
          Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖)) *
        ((Fintype.card ι : ℝ) *
          Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖)) :=
        mul_le_mul hchain hchain hnn
          (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
    _ = (Fintype.card ι : ℝ) ^ 2 *
          Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) *
            ∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖) := by
        rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]; congr 2; ring

/-- Uniform `ℓ¹` bound for generic bi-probabilities along a unitary path on `[0, 1]` in terms of
`unitaryPathLength V`. -/
theorem biProbL1Norm_genericBiProb_unitaryPath_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) (hτIcc : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1) :
    biProbL1Norm (genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j))) ≤
      (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V) := by
  refine (biProbL1Norm_genericBiProb_unitaryPath_le_endpoints b hcont hsa hU₀ hτ).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  rw [unitaryPathLength_apply]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(τ 0), ‖V s‖ :=
    intervalIntegral.integral_nonneg (hτIcc 0).1 fun _ _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ s in (τ (Fin.last n))..1, ‖V s‖ :=
    intervalIntegral.integral_nonneg (hτIcc (Fin.last n)).2 fun _ _ ↦ norm_nonneg _
  have hsplit :
      (∫ s in (0 : ℝ)..(τ 0), ‖V s‖) + (∫ s in (τ 0)..(τ (Fin.last n)), ‖V s‖) +
          (∫ s in (τ (Fin.last n))..1, ‖V s‖) =
        ∫ s in (0 : ℝ)..1, ‖V s‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.norm.intervalIntegrable _ _)
          (hcont.norm.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.norm.intervalIntegrable _ _)
        (hcont.norm.intervalIntegrable _ _)]
  linarith

/-- Supremum form of the uniform `ℓ¹` bound for generic bi-probabilities over all strictly
increasing parameter tuples in `[0, 1]` along a unitary path. -/
theorem sSup_biProbL1Norm_genericBiProb_unitaryPath_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    let S : Set ℝ :=
      { r : ℝ | ∃ (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1),
          r = biProbL1Norm (genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ))) }
    BddAbove S ∧
      sSup S ≤ (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V) := by
  intro S
  set B : ℝ :=
    (Fintype.card ι : ℝ) ^ 2 *
      Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V)
  have hmem : ∀ r ∈ S, r ≤ B := by
    rintro r ⟨_, τ, rfl⟩
    exact biProbL1Norm_genericBiProb_unitaryPath_le b hcont hsa hU₀
      ((Subtype.mono_coe _).comp τ.monotone) (fun j ↦ (τ j).property)
  have hne : S.Nonempty := by
    let τ₀ : Fin 1 ↪o Set.Icc (0 : ℝ) 1 :=
      OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
        (fun i j h ↦ absurd h (by simp [Subsingleton.elim i j]))
    exact ⟨_, 0, τ₀, rfl⟩
  exact ⟨⟨B, hmem⟩, csSup_le hne hmem⟩

/-- Uniform `ℓ¹` bound for generic bi-probabilities along a unitary path whose generator `V` is
assumed continuous and self-adjoint only on `[0, 1]`, extended globally via `TauCeti.extendIcc`. -/
theorem biProbL1Norm_genericBiProb_unitaryPath_extendIcc_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)}
    (hcont : ContinuousOn V (Set.Icc 0 1)) (hsa : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (V s))
    {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) (hτIcc : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1) :
    biProbL1Norm
        (genericBiProb b (fun j ↦ unitaryPath (TauCeti.extendIcc 0 1 zero_le_one V) U₀ (τ j))) ≤
      (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V) := by
  have hcont' : Continuous (TauCeti.extendIcc 0 1 zero_le_one V) :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hcont
  have hsa' : ∀ s, IsSelfAdjoint (TauCeti.extendIcc 0 1 zero_le_one V s) := fun s ↦ by
    rw [TauCeti.extendIcc_apply]
    exact hsa _ (Set.projIcc 0 1 zero_le_one s).property
  have hlen : unitaryPathLength (TauCeti.extendIcc 0 1 zero_le_one V) = unitaryPathLength V := by
    rw [unitaryPathLength_apply, unitaryPathLength_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [TauCeti.extendIcc_of_mem zero_le_one V hs]
  have h := biProbL1Norm_genericBiProb_unitaryPath_le b hcont' hsa' hU₀ hτ hτIcc
  rwa [hlen] at h

end UnitaryPaths

/-! ### Master complex bi-measure extension along a unitary path -/

section UnitaryPathExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Family of generic bi-probability kernels indexed by strictly increasing finite parameter
tuples `τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1` along `unitaryPath V U₀`. -/
def unitaryPathGenericFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H)
    (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι) : ℂ :=
  genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus

/-- Unapplied definitional unfolding of `unitaryPathGenericFamily`. -/
theorem unitaryPathGenericFamily_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H) :
    unitaryPathGenericFamily b V U₀ =
      fun _ τ kPlus kMinus ↦ genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus :=
  by rfl

/-- Evaluation of `unitaryPathGenericFamily` on an ordered parameter tuple and index trajectories.
-/
@[simp] theorem unitaryPathGenericFamily_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (V : ℝ → (H →L[ℂ] H)) (U₀ : H →L[ℂ] H)
    (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι) :
    unitaryPathGenericFamily b V U₀ n τ kPlus kMinus =
      genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus := by rfl

/-- Bi-consistency of `unitaryPathGenericFamily b V U₀` along any unitary path. -/
theorem isBiConsistentFamily_unitaryPathGenericFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    IsBiConsistentFamily (unitaryPathGenericFamily b V U₀) := by
  rw [isBiConsistentFamily_iff]
  intro n τ j kPlus kMinus
  exact genericBiProb_biConsistent b (fun r ↦ unitaryPath_mem_unitary hcont hsa hU₀ (τ r : ℝ))
    j kPlus kMinus

/-- Uniform `ℓ¹` boundedness of `unitaryPathGenericFamily b V U₀` on `Set.Icc (0 : ℝ) 1`. -/
theorem isUniformlyBoundedBiProbFamily_unitaryPathGenericFamily {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    IsUniformlyBoundedBiProbFamily (unitaryPathGenericFamily b V U₀) := by
  rw [isUniformlyBoundedBiProbFamily_iff]
  refine ⟨(Fintype.card ι : ℝ) ^ 2 *
      Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V), fun n τ ↦ ?_⟩
  exact biProbL1Norm_genericBiProb_unitaryPath_le b hcont hsa hU₀
    ((Subtype.mono_coe _).comp τ.monotone) (fun j ↦ (τ j).property)

private instance instNonemptyIccZeroOne : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Master bi-measure extension along a unitary path: `unitaryPathGenericFamily b V U₀` extends
uniquely to a complex measure `𝒬_γ` on `(Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι)`. -/
theorem unitaryPath_genericBiProb_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    ∃! 𝒬_γ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι)),
      ∀ (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι),
        𝒬_γ { p : (Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι) |
          ∀ j : Fin (n + 1), p.1 (τ j) = kPlus j ∧ p.2 (τ j) = kMinus j } =
            genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus :=
  biProbability_extension_theorem (unitaryPathGenericFamily b V U₀)
    (isBiConsistentFamily_unitaryPathGenericFamily b hcont hsa hU₀)
    (isUniformlyBoundedBiProbFamily_unitaryPathGenericFamily b hcont hsa hU₀)

/-- Integral-form master bi-measure extension along a unitary path via coordinate Kronecker
deltas. -/
theorem unitaryPath_genericBiProb_extension_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H)) :
    ∃! 𝒬_γ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι)),
      ∀ (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι),
        ∫ᵛ p, (∏ j : Fin (n + 1),
          (if p.1 (τ j) = kPlus j then (1 : ℂ) else 0) *
            (if p.2 (τ j) = kMinus j then (1 : ℂ) else 0))
            ∂[ContinuousLinearMap.mul ℝ ℂ; 𝒬_γ] =
          genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus :=
  biProbability_extension_theorem_integral (unitaryPathGenericFamily b V U₀)
    (isBiConsistentFamily_unitaryPathGenericFamily b hcont hsa hU₀)
    (isUniformlyBoundedBiProbFamily_unitaryPathGenericFamily b hcont hsa hU₀)

/-- Total mass of the unitary-path master bi-measure equals the Hilbert-space dimension
`Fintype.card ι`. -/
theorem unitaryPath_genericBiProb_extension_univ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {𝒬_γ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι))}
    (h𝒬 : ∀ (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι),
      𝒬_γ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kPlus j ∧ p.2 (τ j) = kMinus j } =
        genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus) :
    𝒬_γ Set.univ = (Fintype.card ι : ℂ) := by
  let τ₀ : Fin 1 ↪o Set.Icc (0 : ℝ) 1 :=
    OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
      (fun i j h ↦ absurd h (by simp [Subsingleton.elim i j]))
  rw [biProbability_extension_univ_eq (B := unitaryPathGenericFamily b V U₀) h𝒬 0 τ₀]
  exact genericBiProb_sum_eq_card b (fun j ↦ unitaryPath_mem_unitary hcont hsa hU₀ (τ₀ j : ℝ))

/-- Total variation bound for the unitary-path master bi-measure in terms of
`unitaryPathLength V`. -/
theorem unitaryPath_genericBiProb_extension_variation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : OrthonormalBasis ι ℂ H) {V : ℝ → (H →L[ℂ] H)} (hcont : Continuous V)
    (hsa : ∀ s, IsSelfAdjoint (V s)) {U₀ : H →L[ℂ] H} (hU₀ : U₀ ∈ unitary (H →L[ℂ] H))
    {𝒬_γ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι))}
    (h𝒬 : ∀ (n : ℕ) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (n + 1) → ι),
      𝒬_γ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kPlus j ∧ p.2 (τ j) = kMinus j } =
        genericBiProb b (fun j ↦ unitaryPath V U₀ (τ j : ℝ)) kPlus kMinus) :
    𝒬_γ.variation.real Set.univ ≤
      (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * unitaryPathLength V) :=
  biProbability_extension_variation_le (B := unitaryPathGenericFamily b V U₀)
    (isBiConsistentFamily_unitaryPathGenericFamily b hcont hsa hU₀)
    (fun _ τ ↦ biProbL1Norm_genericBiProb_unitaryPath_le b hcont hsa hU₀
      ((Subtype.mono_coe _).comp τ.monotone) (fun j ↦ (τ j).property))
    h𝒬

end UnitaryPathExtension

/-! ### Unitary path interpolation, path stitching, and multi-observable reconstruction -/

section UnitaryInterpolationAndStitching

/-- Nonnegative continuous bump function `s ↦ max 0 (6 * s * (1 - s))` supported on `[0, 1]`
with unit integral over `[0, 1]`. -/
def unitaryBump (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

/-- Unapplied definitional unfolding of `unitaryBump`. -/
theorem unitaryBump_def : unitaryBump = fun s : ℝ ↦ max 0 (6 * s * (1 - s)) := by rfl

/-- Pointwise evaluation of `unitaryBump`. -/
@[simp] theorem unitaryBump_apply (s : ℝ) : unitaryBump s = max 0 (6 * s * (1 - s)) := by rfl

/-- Global continuity of `unitaryBump`. -/
theorem continuous_unitaryBump : Continuous unitaryBump :=
  continuous_const.max
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))

/-- Nonnegativity of `unitaryBump`. -/
theorem unitaryBump_nonneg (s : ℝ) : 0 ≤ unitaryBump s := le_max_left 0 _

private lemma unitaryBump_of_le_zero {s : ℝ} (hs : s ≤ 0) : unitaryBump s = 0 :=
  max_eq_left (by nlinarith)

private lemma unitaryBump_of_one_le {s : ℝ} (hs : 1 ≤ s) : unitaryBump s = 0 :=
  max_eq_left (by nlinarith)

private lemma unitaryBump_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitaryBump s = 6 * s * (1 - s) :=
  max_eq_right (by nlinarith [hs.1, hs.2])

/-- Unit-integral normalization `∫₀¹ unitaryBump s ds = 1`. -/
theorem integral_unitaryBump : ∫ s in (0 : ℝ)..1, unitaryBump s = 1 := by
  have hcongr :
      (∫ s in (0 : ℝ)..1, unitaryBump s) = ∫ s in (0 : ℝ)..1, (6 * s - 6 * s ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs; rw [unitaryBump_of_mem_Icc hs]; ring
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * s - 6 * s ^ 2) s := fun s _ ↦ by
    convert ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2) using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ 6 * s - 6 * s ^ 2) volume 0 1 :=
    ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

private lemma isSelfAdjoint_finset_sum {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [StarAddMonoid R] (s : Finset ι) {f : ι → R} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq

private lemma exists_unitary_orthonormal_eigenbasis :
    ∀ (d : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
      Module.finrank ℂ H = d → ∀ {W : H →L[ℂ] H}, W ∈ unitary (H →L[ℂ] H) →
        ∃ (b : OrthonormalBasis (Fin d) ℂ H) (θ : Fin d → ℝ),
          ∀ k : Fin d, W (b k) = Complex.exp (-Complex.I * (θ k : ℂ)) • b k
  | 0, H, _, _, _, hd, _, _ => by
    have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd
    have hon : Orthonormal ℂ (Fin.elim0 : Fin 0 → H) :=
      ⟨fun i ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i⟩
    refine ⟨OrthonormalBasis.mk hon fun x _ ↦ ?_, Fin.elim0, fun k ↦ Fin.elim0 k⟩
    rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
  | m + 1, H, _, _, _, hd, W, hW => by
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hd]; exact Nat.succ_pos m)
    obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue W.toLinearMap
    obtain ⟨v₀, hv₀⟩ := hμ_eig.exists_hasEigenvector
    let v : H := (‖v₀‖⁻¹ : ℝ) • v₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀.2)]
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
    have hv₀_eq : W v₀ = μ • v₀ := hv₀.apply_eq_smul
    have hWv : W v = μ • v := by
      dsimp only [v]; rw [ContinuousLinearMap.map_smul_of_tower, hv₀_eq, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 := norm_apply_of_mem_unitary hW v
      rwa [hWv, norm_smul, hv_norm, mul_one] at h1
    obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff μ).mp hμ_norm
    let θ₀ : ℝ := -φ
    have hθ₀ : Complex.exp (-Complex.I * (θ₀ : ℂ)) = μ := by
      rw [← hφ]; congr 1; dsimp [θ₀]; push_cast; ring
    have hμ_ne : μ ≠ 0 := fun h ↦ by simp [h] at hμ_norm
    have hstarWv : (star W) v = μ⁻¹ • v := by
      have h1 : (star W) (W v) = v := by
        change (star W * W) v = v; rw [(Unitary.mem_iff.mp hW).1]; rfl
      rw [hWv, map_smul] at h1
      calc (star W) v = μ⁻¹ • (μ • (star W) v) := (inv_smul_smul₀ hμ_ne _).symm
        _ = μ⁻¹ • v := by rw [h1]
    let K : Submodule ℂ H := (ℂ ∙ v)ᗮ
    have hW_mem : ∀ x : K, W (x : H) ∈ K := fun x ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hx := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hstarWv, inner_smul_right, hx, mul_zero]
    have hstarW_mem : ∀ x : K, (star W) (x : H) ∈ K := fun x ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hx := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hWv,
        inner_smul_right, hx, mul_zero]
    let WK : K →L[ℂ] K := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨W (x : H), hW_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (map_add W _ _)
        map_smul' := fun c x ↦ Subtype.ext (map_smul W c _) }
    let WK_adj : K →L[ℂ] K := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨(star W) (x : H), hstarW_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (star W) _ _)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (star W) c _) }
    have hstar_WK : star WK = WK_adj :=
      ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        change ⟪(x : H), W (y : H)⟫_ℂ = ⟪(star W) (x : H), (y : H)⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hWK_unitary : WK ∈ unitary (K →L[ℂ] K) := by
      obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hW
      rw [Unitary.mem_iff, hstar_WK]
      refine ⟨ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_,
        ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_⟩
      · change ((star W) * W) (x : H) = (x : H); rw [h1]; rfl
      · change (W * (star W)) (x : H) = (x : H); rw [h2]; rfl
    have hK_dim : Module.finrank ℂ K = m := by
      have hsum := (ℂ ∙ v).finrank_add_finrank_orthogonal
      have hspan : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv_ne
      dsimp only [K]; omega
    obtain ⟨bK, θK, hbK⟩ := exists_unitary_orthonormal_eigenbasis m hK_dim hWK_unitary
    let e : Fin (m + 1) → H := Fin.cons v (fun i ↦ (bK i : H))
    have hon : Orthonormal ℂ e := by
      refine ⟨fun j ↦ Fin.cases hv_norm (fun i ↦ bK.orthonormal.1 i) j, ?_⟩
      intro j k
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> refine Fin.cases ?_ (fun l ↦ ?_) k <;> intro hjk
      · exact absurd rfl hjk
      · have hl := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK l).property
        simpa [e] using (inner_conj_symm v (bK l : H)).symm.trans (by simp [hl])
      · simpa [e] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK i).property
      · exact bK.orthonormal.2 fun h ↦ hjk (congr_arg Fin.succ h)
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [finrank_span_eq_card hon.linearIndependent, hd, Fintype.card_fin]
    refine ⟨OrthonormalBasis.mk hon hsp, Fin.cons θ₀ θK, fun k ↦ ?_⟩
    rw [show (OrthonormalBasis.mk hon hsp : Fin (m + 1) → H) k = e k by simp]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · dsimp only [e]; rw [Fin.cons_zero, Fin.cons_zero, hθ₀, hWv]
    · dsimp only [e]; rw [Fin.cons_succ, Fin.cons_succ]
      exact (congr_arg Subtype.val (hbK i) : W (bK i : H) = _)

/-- Every unitary operator `W` on a finite-dimensional complex Hilbert space is generated over
`[0, 1]` by a smooth bump-modulated self-adjoint operator `s ↦ unitaryBump s • A`. -/
theorem exists_selfAdjoint_generator_of_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) :
    ∃ A : H →L[ℂ] H, IsSelfAdjoint A ∧
      unitaryPropagator (fun s ↦ unitaryBump s • A) 1 0 = W := by
  obtain ⟨b, θ, hb⟩ := exists_unitary_orthonormal_eigenbasis (Module.finrank ℂ H) rfl hW
  let P : Fin (Module.finrank ℂ H) → (H →L[ℂ] H) := fun k ↦ InnerProductSpace.rankOne ℂ (b k) (b k)
  let A : H →L[ℂ] H := ∑ k, θ k • P k
  have hP_sa : ∀ k, IsSelfAdjoint (P k) := fun k ↦ by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hA_sa : IsSelfAdjoint A :=
    isSelfAdjoint_finset_sum Finset.univ fun k _ ↦ by
      rw [IsSelfAdjoint, star_smul, star_trivial, (hP_sa k).star_eq]
  have hP_mul : ∀ j k, P j * P k = if j = k then P k else 0 := fun j k ↦ by
    ext x
    simp only [P, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      InnerProductSpace.rankOne_apply, map_smul, smul_smul]
    split_ifs with hjk
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    · rw [b.orthonormal.2 hjk, mul_zero, zero_smul, zero_apply]
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, unitaryBump u
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (unitaryBump s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_unitaryBump.intervalIntegrable 0 s)
      (continuous_unitaryBump.stronglyMeasurableAtFilter _ _) continuous_unitaryBump.continuousAt
  let Y : ℝ → (H →L[ℂ] H) :=
    fun s ↦ ∑ k, Complex.exp (-Complex.I * (Φ s : ℂ) * (θ k : ℂ)) • P k
  have hY_deriv : ∀ s : ℝ, HasDerivAt Y (((-Complex.I) • (unitaryBump s • A)) * Y s) s := fun s ↦ by
    have hprod_eq :
        (((-Complex.I) • (unitaryBump s • A)) * Y s) =
          ∑ k, ((-Complex.I * (unitaryBump s : ℂ) * (θ k : ℂ)) *
              Complex.exp (-Complex.I * (Φ s : ℂ) * (θ k : ℂ))) • P k := by
      dsimp only [A, Y]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      have hterm : ∀ k,
          ((-Complex.I) • (unitaryBump s • (θ j • P j))) *
              (Complex.exp (-Complex.I * (Φ s : ℂ) * (θ k : ℂ)) • P k) =
            if j = k then ((-Complex.I * (unitaryBump s : ℂ) * (θ k : ℂ)) *
              Complex.exp (-Complex.I * (Φ s : ℂ) * (θ k : ℂ))) • P k else 0 := fun k ↦ by
        have hsmul : ∀ (r : ℝ) (T : H →L[ℂ] H), r • T = (r : ℂ) • T := fun _ _ ↦ rfl
        rw [hsmul (θ j), hsmul (unitaryBump s), smul_smul, smul_smul, smul_mul_smul_comm,
          hP_mul j k]
        split_ifs with hjk
        · subst hjk; congr 1
        · simp
      simp_rw [hterm]; simp
    rw [hprod_eq]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hΦc : HasDerivAt (fun u : ℝ ↦ (Φ u : ℂ)) (unitaryBump s : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hΦ_deriv s)
    have hc : HasDerivAt (fun u : ℝ ↦ -Complex.I * (Φ u : ℂ) * (θ k : ℂ))
        (-Complex.I * (unitaryBump s : ℂ) * (θ k : ℂ)) s := by
      simpa [mul_assoc] using (hΦc.const_mul (-Complex.I)).mul_const (θ k : ℂ)
    have hexp := hc.cexp
    rw [mul_comm (Complex.exp _)] at hexp
    exact hexp.smul_const (P k)
  have hcont_gen : Continuous (fun s : ℝ ↦ (-Complex.I) • (unitaryBump s • A)) :=
    (continuous_unitaryBump.smul continuous_const).const_smul (-Complex.I)
  have hY_prop := TauCeti.eq_linearPropagator_mul hcont_gen hY_deriv 1 0
  have hY0 : Y 0 = 1 := by
    dsimp only [Y, Φ, P]
    simp only [intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_smul]
    exact b.sum_rankOne_eq_id
  have hY1 : Y 1 = W := by
    have hΦ1 : Φ 1 = 1 := integral_unitaryBump
    dsimp only [Y]; rw [hΦ1, Complex.ofReal_one, mul_one]
    ext x; conv_rhs => rw [← b.sum_repr' x]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hb k, smul_apply]
    simp only [P, InnerProductSpace.rankOne_apply, smul_smul]; congr 1; ring
  refine ⟨A, hA_sa, ?_⟩
  rw [unitaryPropagator_def]; rw [hY0, mul_one, hY1] at hY_prop; exact hY_prop.symm

private lemma unitaryPropagator_eq_of_eqOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {V₁ V₂ : ℝ → (H →L[ℂ] H)}
    (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) {a b t s : ℝ}
    (heq : Set.EqOn V₁ V₂ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    unitaryPropagator V₁ t s = unitaryPropagator V₂ t s := by
  rw [unitaryPropagator_def, unitaryPropagator_def]
  exact TauCeti.linearPropagator_eq_of_eqOn (by fun_prop) (by fun_prop)
    (fun u hu ↦ congr_arg ((-Complex.I) • ·) (heq hu)) ht hs

private lemma unitaryPropagator_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {V : ℝ → (H →L[ℂ] H)} (hV : Continuous V) (a : ℝ) {k : ℝ}
    (hk : k ≠ 0) (s : ℝ) :
    unitaryPropagator (fun u ↦ k • V (k * u - a)) ((a + s) / k) (a / k) =
      unitaryPropagator V s 0 := by
  let W : ℝ → (H →L[ℂ] H) := fun u ↦ k • V (k * u - a)
  have hW : Continuous W := by dsimp only [W]; fun_prop
  let Y : ℝ → (H →L[ℂ] H) := fun r ↦ unitaryPropagator W ((a + r) / k) (a / k)
  have hY : ∀ r : ℝ, HasDerivAt Y (((-Complex.I) • V r) * Y r) r := fun r ↦ by
    have haff : HasDerivAt (fun u : ℝ ↦ (a + u) / k) k⁻¹ r := by
      simpa [one_div] using ((hasDerivAt_id r).const_add a).div_const k
    have hcomp := (hasDerivAt_unitaryPropagator_left hW ((a + r) / k) (a / k)).scomp r haff
    have hval :
        k⁻¹ • (((-Complex.I) • W ((a + r) / k)) * Y r) = ((-Complex.I) • V r) * Y r := by
      dsimp only [W]
      rw [show k * ((a + r) / k) - a = r by rw [mul_div_cancel₀ _ hk, add_sub_cancel_left]]
      ext x
      simp only [smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_comm k⁻¹ (-Complex.I), smul_smul, inv_mul_cancel₀ hk, one_smul]
    rwa [hval] at hcomp
  have hp_cont : Continuous (fun r : ℝ ↦ (-Complex.I) • V r) := by fun_prop
  have heq := TauCeti.eq_linearPropagator_mul hp_cont hY s 0
  have hY0 : Y 0 = 1 := by dsimp only [Y]; rw [add_zero]; exact unitaryPropagator_self hW (a / k)
  rw [hY0, mul_one, ← unitaryPropagator_def] at heq; exact heq

/-- Smooth unitary interpolation of any finite tuple of unitary operators: for every
`U : Fin (n + 1) → (H →L[ℂ] H)` of unitary operators on `[FiniteDimensional ℂ H]`, there exist a
continuous self-adjoint generator `V` and an order embedding `τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1`
with `τ 0 = 0` such that `unitaryPath V (U 0) (τ r : ℝ) = U r` for all `r`. -/
theorem exists_unitaryPath_interpolating_tuple {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {n : ℕ}
    {U : Fin (n + 1) → (H →L[ℂ] H)} (hU : ∀ r, U r ∈ unitary (H →L[ℂ] H)) :
    ∃ (V : ℝ → (H →L[ℂ] H)) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1),
      Continuous V ∧ (∀ s, IsSelfAdjoint (V s)) ∧ (τ 0 : ℝ) = 0 ∧
        ∀ r : Fin (n + 1), unitaryPath V (U 0) (τ r : ℝ) = U r := by
  let m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  let τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1 :=
    OrderEmbedding.ofStrictMono
      (fun r : Fin (n + 1) ↦ ⟨(r.val : ℝ) / m, ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by dsimp only [m]; exact_mod_cast r.isLt.le)⟩⟩)
      (fun i j hij ↦
        Subtype.mk_lt_mk.mpr (div_lt_div_of_pos_right (by exact_mod_cast hij) hm_pos))
  have hτ_coe : ∀ r : Fin (n + 1), (τ r : ℝ) = (r.val : ℝ) / m := fun _ ↦ rfl
  have hW_unit : ∀ j : Fin n, U j.succ * star (U j.castSucc) ∈ unitary (H →L[ℂ] H) := fun j ↦ by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp (hU j.castSucc)
    exact Submonoid.mul_mem _ (hU j.succ)
      (Unitary.mem_iff.mpr ⟨by simpa using h2, by simpa using h1⟩)
  choose A hA_sa hA_prop using fun j : Fin n ↦ exists_selfAdjoint_generator_of_unitary (hW_unit j)
  let V_seg : Fin n → ℝ → (H →L[ℂ] H) :=
    fun j u ↦ m • (unitaryBump (m * u - (j.val : ℝ)) • A j)
  let V : ℝ → (H →L[ℂ] H) := fun u ↦ ∑ j : Fin n, V_seg j u
  have hV_seg_cont : ∀ j : Fin n, Continuous (V_seg j) := fun _ ↦ by
    simp only [V_seg, unitaryBump_apply]; fun_prop
  have hV_cont : Continuous V := by simp only [V, V_seg, unitaryBump_apply]; fun_prop
  have hV_sa : ∀ s, IsSelfAdjoint (V s) := fun s ↦
    isSelfAdjoint_finset_sum Finset.univ fun j _ ↦ by
      dsimp only [V_seg]
      rw [IsSelfAdjoint, star_smul, star_smul, star_trivial, star_trivial, (hA_sa j).star_eq]
  have hseg_eq : ∀ j : Fin n,
      Set.EqOn V (V_seg j) (Set.Icc (τ j.castSucc : ℝ) (τ j.succ : ℝ)) := fun j u hu ↦ by
    dsimp only [V]
    rw [Finset.sum_eq_single j]
    · intro i _ hij; dsimp only [V_seg]
      have hu1 : (j.val : ℝ) ≤ m * u := by
        simpa [mul_comm] using (div_le_iff₀ hm_pos).mp (by simpa [hτ_coe] using hu.1)
      have hu2 : m * u ≤ (j.val : ℝ) + 1 := by
        simpa [mul_comm] using
          (le_div_iff₀ hm_pos).mp (by simpa [hτ_coe, Nat.cast_add] using hu.2)
      have harg : unitaryBump (m * u - (i.val : ℝ)) = 0 := by
        rcases lt_trichotomy i.val j.val with hij_lt | hij_eq | hji_lt
        · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij_lt
          exact unitaryBump_of_one_le (by linarith)
        · exact absurd (Fin.ext hij_eq) hij
        · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji_lt
          exact unitaryBump_of_le_zero (by linarith)
      rw [harg, zero_smul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hstep : ∀ j : Fin n,
      unitaryPropagator V (τ j.succ : ℝ) (τ j.castSucc : ℝ) = U j.succ * star (U j.castSucc) :=
    fun j ↦ by
      have hle : (τ j.castSucc : ℝ) ≤ (τ j.succ : ℝ) :=
        Subtype.coe_le_coe.mpr (τ.monotone (Fin.castSucc_le_succ j))
      rw [unitaryPropagator_eq_of_eqOn hV_cont (hV_seg_cont j) (hseg_eq j)
        ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩, hτ_coe, hτ_coe]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      exact (unitaryPropagator_scale (V := fun s ↦ unitaryBump s • A j)
        (continuous_unitaryBump.smul continuous_const) (j.val : ℝ) hm_pos.ne' 1).trans (hA_prop j)
  refine ⟨V, τ, hV_cont, hV_sa, by simp [hτ_coe], fun r ↦ Fin.induction ?_ (fun j ih ↦ ?_) r⟩
  · rw [show (τ 0 : ℝ) = 0 by simp [hτ_coe], unitaryPath_zero hV_cont]
  · rw [unitaryPath_eq_mul hV_cont (U 0) (τ j.succ : ℝ) (τ j.castSucc : ℝ), ih, hstep j,
      mul_assoc, (Unitary.mem_iff.mp (hU j.castSucc)).1, mul_one]

/-- Path stitching for two continuous self-adjoint unitary paths `(V₁, U₁)` and `(V₂, U₂)` on
`[0, 1]`: there exist a single continuous self-adjoint stitched generator `V` starting at `U₁`
and order embeddings `ι₁, ι₂ : Set.Icc (0 : ℝ) 1 ↪o Set.Icc (0 : ℝ) 1` such that
`unitaryPath V U₁` restricts along `ι₁` and `ι₂` to `unitaryPath V₁ U₁` and `unitaryPath V₂ U₂`,
and any master bi-measures `𝒬₁, 𝒬₂` of the two constituent paths are pushforwards via
`restrictTrajPair` of the master bi-measure `𝒬_Γ` of the stitched path. -/
theorem exists_stitched_unitaryPath_two {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (b : OrthonormalBasis ι ℂ H)
    {V₁ V₂ : ℝ → (H →L[ℂ] H)} (hV₁ : Continuous V₁) (hsa₁ : ∀ s, IsSelfAdjoint (V₁ s))
    (hV₂ : Continuous V₂) (hsa₂ : ∀ s, IsSelfAdjoint (V₂ s))
    {U₁ U₂ : H →L[ℂ] H} (hU₁ : U₁ ∈ unitary (H →L[ℂ] H)) (hU₂ : U₂ ∈ unitary (H →L[ℂ] H)) :
    ∃ (V : ℝ → (H →L[ℂ] H)) (ι₁ ι₂ : Set.Icc (0 : ℝ) 1 ↪o Set.Icc (0 : ℝ) 1),
      Continuous V ∧ (∀ s, IsSelfAdjoint (V s)) ∧
        (∀ s : Set.Icc (0 : ℝ) 1, unitaryPath V U₁ (ι₁ s : ℝ) = unitaryPath V₁ U₁ (s : ℝ)) ∧
        (∀ s : Set.Icc (0 : ℝ) 1, unitaryPath V U₁ (ι₂ s : ℝ) = unitaryPath V₂ U₂ (s : ℝ)) ∧
        ∀ {𝒬_Γ 𝒬₁ 𝒬₂ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι))},
          (∀ n τ kP kM,
            𝒬_Γ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kP j ∧ p.2 (τ j) = kM j } =
              unitaryPathGenericFamily b V U₁ n τ kP kM) →
          (∀ n τ kP kM,
            𝒬₁ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kP j ∧ p.2 (τ j) = kM j } =
              unitaryPathGenericFamily b V₁ U₁ n τ kP kM) →
          (∀ n τ kP kM,
            𝒬₂ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kP j ∧ p.2 (τ j) = kM j } =
              unitaryPathGenericFamily b V₂ U₂ n τ kP kM) →
          𝒬_Γ.map (restrictTrajPair ι₁) = 𝒬₁ ∧ 𝒬_Γ.map (restrictTrajPair ι₂) = 𝒬₂ := by
  let rampL : ℝ → ℝ := fun u ↦ min 1 (max 0 (2 - 5 * u))
  let rampR : ℝ → ℝ := fun u ↦ min 1 (max 0 (5 * u - 3))
  let VL : ℝ → (H →L[ℂ] H) := fun u ↦ ((5 : ℝ) * rampL u) • V₁ (5 * u - 0)
  let VR : ℝ → (H →L[ℂ] H) := fun u ↦ ((5 : ℝ) * rampR u) • V₂ (5 * u - 4)
  have hVL_cont : Continuous VL := by dsimp only [VL, rampL]; fun_prop
  have hVR_cont : Continuous VR := by dsimp only [VR, rampR]; fun_prop
  have hVL_sa : ∀ s, IsSelfAdjoint (VL s) := fun s ↦ by
    dsimp only [VL]; rw [IsSelfAdjoint, star_smul, star_trivial, (hsa₁ _).star_eq]
  have hVR_sa : ∀ s, IsSelfAdjoint (VR s) := fun s ↦ by
    dsimp only [VR]; rw [IsSelfAdjoint, star_smul, star_trivial, (hsa₂ _).star_eq]
  let U_afterL : H →L[ℂ] H := unitaryPropagator VL (2 / 5) 0 * U₁
  let U_beforeR : H →L[ℂ] H := unitaryPropagator VR (3 / 5) (4 / 5) * U₂
  have hU_afterL : U_afterL ∈ unitary (H →L[ℂ] H) :=
    Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hVL_cont hVL_sa _ _) hU₁
  have hU_beforeR : U_beforeR ∈ unitary (H →L[ℂ] H) :=
    Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hVR_cont hVR_sa _ _) hU₂
  have hW_mid : U_beforeR * star U_afterL ∈ unitary (H →L[ℂ] H) := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hU_afterL
    exact Submonoid.mul_mem _ hU_beforeR
      (Unitary.mem_iff.mpr ⟨by simpa using h2, by simpa using h1⟩)
  obtain ⟨A_mid, hA_mid_sa, hA_mid_prop⟩ := exists_selfAdjoint_generator_of_unitary hW_mid
  let VM : ℝ → (H →L[ℂ] H) := fun u ↦ (5 : ℝ) • (unitaryBump (5 * u - 2) • A_mid)
  have hVM_cont : Continuous VM := by simp only [VM, unitaryBump_apply]; fun_prop
  have hVM_sa : ∀ s, IsSelfAdjoint (VM s) := fun s ↦ by
    dsimp only [VM]
    rw [IsSelfAdjoint, star_smul, star_smul, star_trivial, star_trivial, hA_mid_sa.star_eq]
  let V : ℝ → (H →L[ℂ] H) := fun u ↦ VL u + VM u + VR u
  have hV_cont : Continuous V := (hVL_cont.add hVM_cont).add hVR_cont
  have hV_sa : ∀ s, IsSelfAdjoint (V s) := fun s ↦ ((hVL_sa s).add (hVM_sa s)).add (hVR_sa s)
  let ι₁ : Set.Icc (0 : ℝ) 1 ↪o Set.Icc (0 : ℝ) 1 :=
    OrderEmbedding.ofStrictMono
      (fun s ↦ ⟨(s : ℝ) / 5, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩)
      (fun s₁ s₂ h ↦ Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp h]))
  let ι₂ : Set.Icc (0 : ℝ) 1 ↪o Set.Icc (0 : ℝ) 1 :=
    OrderEmbedding.ofStrictMono
      (fun s ↦ ⟨(4 + (s : ℝ)) / 5, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩)
      (fun s₁ s₂ h ↦ Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp h]))
  have hV_eq_VL : Set.EqOn V VL (Set.Icc 0 (2 / 5)) := fun u hu ↦ by
    dsimp only [V, VM, VR, rampR]
    rw [unitaryBump_of_le_zero (by linarith [hu.2]), max_eq_left (by linarith [hu.2]),
      min_eq_right zero_le_one, zero_smul, smul_zero, mul_zero, zero_smul, add_zero, add_zero]
  have hV_eq_VM : Set.EqOn V VM (Set.Icc (2 / 5) (3 / 5)) := fun u hu ↦ by
    dsimp only [V, VL, VR, rampL, rampR]
    rw [max_eq_left (by linarith [hu.1]), max_eq_left (by linarith [hu.2]),
      min_eq_right zero_le_one, mul_zero, zero_smul, zero_smul, zero_add, add_zero]
  have hV_eq_VR : Set.EqOn V VR (Set.Icc (3 / 5) 1) := fun u hu ↦ by
    dsimp only [V, VL, VM, rampL]
    rw [max_eq_left (by linarith [hu.1]), min_eq_right zero_le_one,
      unitaryBump_of_one_le (by linarith [hu.1]), mul_zero, zero_smul, zero_smul, smul_zero,
      zero_add, zero_add]
  have hpath1 : ∀ s : Set.Icc (0 : ℝ) 1,
      unitaryPath V U₁ (ι₁ s : ℝ) = unitaryPath V₁ U₁ (s : ℝ) := fun s ↦ by
    let r : ℝ := (s : ℝ)
    have hr_mem : r / 5 ∈ Set.Icc (0 : ℝ) (1 / 5) :=
      ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
    have hV_eq1 : Set.EqOn V (fun u ↦ (5 : ℝ) • V₁ (5 * u - 0)) (Set.Icc 0 (1 / 5)) :=
      fun u hu ↦ by
        rw [hV_eq_VL ⟨hu.1, by linarith [hu.2]⟩]; dsimp only [VL, rampL]
        rw [min_eq_left (le_trans (by linarith [hu.2]) (le_max_right 0 _)), mul_one]
    rw [unitaryPath_apply, unitaryPath_apply]
    change unitaryPropagator V (r / 5) 0 * U₁ = unitaryPropagator V₁ r 0 * U₁
    congr 1
    rw [unitaryPropagator_eq_of_eqOn hV_cont (by fun_prop) hV_eq1 hr_mem ⟨le_rfl, by norm_num⟩]
    simpa using unitaryPropagator_scale hV₁ 0 (by norm_num : (5 : ℝ) ≠ 0) r
  have hpath_at_4_5 : unitaryPath V U₁ (4 / 5) = U₂ := by
    have h2_5 : unitaryPath V U₁ (2 / 5) = U_afterL := by
      rw [unitaryPath_apply, unitaryPropagator_eq_of_eqOn hV_cont hVL_cont hV_eq_VL
        ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩]
    have hmid : unitaryPropagator V (3 / 5) (2 / 5) = U_beforeR * star U_afterL := by
      rw [unitaryPropagator_eq_of_eqOn hV_cont hVM_cont hV_eq_VM
        ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩]
      have hsc := unitaryPropagator_scale (V := fun s ↦ unitaryBump s • A_mid)
        (continuous_unitaryBump.smul continuous_const) 2 (by norm_num : (5 : ℝ) ≠ 0) 1
      norm_num at hsc; exact hsc.trans hA_mid_prop
    have h3_5 : unitaryPath V U₁ (3 / 5) = U_beforeR := by
      rw [unitaryPath_eq_mul hV_cont U₁ (3 / 5) (2 / 5), h2_5, hmid, mul_assoc,
        (Unitary.mem_iff.mp hU_afterL).1, mul_one]
    rw [unitaryPath_eq_mul hV_cont U₁ (4 / 5) (3 / 5), h3_5,
      unitaryPropagator_eq_of_eqOn hV_cont hVR_cont hV_eq_VR
        ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩]
    dsimp only [U_beforeR]
    rw [← mul_assoc, unitaryPropagator_mul hVR_cont, unitaryPropagator_self hVR_cont, one_mul]
  have hpath2 : ∀ s : Set.Icc (0 : ℝ) 1,
      unitaryPath V U₁ (ι₂ s : ℝ) = unitaryPath V₂ U₂ (s : ℝ) := fun s ↦ by
    let r : ℝ := (s : ℝ)
    have hr_mem : (4 + r) / 5 ∈ Set.Icc (4 / 5 : ℝ) 1 :=
      ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
    have hV_eq2 : Set.EqOn V (fun u ↦ (5 : ℝ) • V₂ (5 * u - 4)) (Set.Icc (4 / 5) 1) :=
      fun u hu ↦ by
        rw [hV_eq_VR ⟨by linarith [hu.1], hu.2⟩]; dsimp only [VR, rampR]
        rw [min_eq_left (le_trans (by linarith [hu.1]) (le_max_right 0 _)), mul_one]
    rw [unitaryPath_eq_mul hV_cont U₁ (ι₂ s : ℝ) (4 / 5), hpath_at_4_5, unitaryPath_apply]
    congr 1
    change unitaryPropagator V ((4 + r) / 5) (4 / 5) = unitaryPropagator V₂ r 0
    rw [unitaryPropagator_eq_of_eqOn hV_cont (by fun_prop) hV_eq2 hr_mem ⟨le_rfl, by norm_num⟩]
    exact unitaryPropagator_scale hV₂ 4 (by norm_num : (5 : ℝ) ≠ 0) r
  refine ⟨V, ι₁, ι₂, hV_cont, hV_sa, hpath1, hpath2, fun h𝒬_Γ h𝒬₁ h𝒬₂ ↦ ⟨?_, ?_⟩⟩
  · refine biProbability_extension_map_restrictTrajPair
      (B := unitaryPathGenericFamily b V U₁) ι₁ h𝒬_Γ fun n τ kP kM ↦ ?_
    rw [h𝒬₁ n τ kP kM, unitaryPathGenericFamily_apply, unitaryPathGenericFamily_apply]
    exact congr_arg (fun W ↦ genericBiProb b W kP kM) (funext fun j ↦ (hpath1 (τ j)).symm)
  · refine biProbability_extension_map_restrictTrajPair
      (B := unitaryPathGenericFamily b V U₁) ι₂ h𝒬_Γ fun n τ kP kM ↦ ?_
    rw [h𝒬₂ n τ kP kM, unitaryPathGenericFamily_apply, unitaryPathGenericFamily_apply]
    exact congr_arg (fun W ↦ genericBiProb b W kP kM) (funext fun j ↦ (hpath2 (τ j)).symm)

/-- Reconstruction of any multi-observable quantum bi-probability distribution from a single
unitary-path master complex bi-measure: for every multi-observable tuple `(ham, ρ, P, t)` with
eigenbasis decompositions over `b`, there exist a continuous self-adjoint unitary path `(V, U_ρ)`,
a strictly increasing parameter tuple `τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1`, and the unique
master bi-measure `𝒬_γ` of `(V, U_ρ)` reconstructing `multiObsQuantumBiProb ham ρ P t` both via
cylinder evaluations and via coordinate Kronecker-delta integrals. -/
theorem exists_masterBiMeasure_reconstructing_multiObsQuantumBiProb
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {Ω : Fin n → Type*} [∀ j, DecidableEq (Ω j)]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {U_ρ : H →L[ℂ] H} (hU_ρ : U_ρ ∈ unitary (H →L[ℂ] H))
    {ρ_eig : ι → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ_eig k)
    {ρ : H →ₗ[ℂ] H} (hρ_eq : ρ = ∑ k : ι, (ρ_eig k : ℂ) • genericProj b U_ρ k)
    {U_F : Fin n → (H →L[ℂ] H)} (hU_F : ∀ j, U_F j ∈ unitary (H →L[ℂ] H))
    (eig : ∀ j : Fin n, ι → Ω j) {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, P j = Finsupp.mapDomain (eig j)
      (Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U_F j) k))
    (t : Fin n → ℝ) :
    ∃ (V : ℝ → (H →L[ℂ] H)) (τ : Fin (n + 1) ↪o Set.Icc (0 : ℝ) 1)
      (𝒬_γ : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι))),
      Continuous V ∧ (∀ s, IsSelfAdjoint (V s)) ∧
        (∀ (m : ℕ) (σ : Fin (m + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (m + 1) → ι),
          𝒬_γ { p | ∀ j : Fin (m + 1), p.1 (σ j) = kPlus j ∧ p.2 (σ j) = kMinus j } =
            genericBiProb b (fun j ↦ unitaryPath V U_ρ (σ j : ℝ)) kPlus kMinus) ∧
        (∀ 𝒬' : ComplexMeasure ((Set.Icc (0 : ℝ) 1 → ι) × (Set.Icc (0 : ℝ) 1 → ι)),
          (∀ (m : ℕ) (σ : Fin (m + 1) ↪o Set.Icc (0 : ℝ) 1) (kPlus kMinus : Fin (m + 1) → ι),
            𝒬' { p | ∀ j : Fin (m + 1), p.1 (σ j) = kPlus j ∧ p.2 (σ j) = kMinus j } =
              genericBiProb b (fun j ↦ unitaryPath V U_ρ (σ j : ℝ)) kPlus kMinus) →
          𝒬' = 𝒬_γ) ∧
        (∀ fPlus fMinus : ∀ j : Fin n, Ω j,
          multiObsQuantumBiProb ham ρ P t fPlus fMinus =
            ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
              (∏ j : Fin n,
                (if eig j (kPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
                  (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
                ((Real.sqrt (ρ_eig (kPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
                𝒬_γ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kPlus j ∧ p.2 (τ j) = kMinus j }) ∧
        (∀ fPlus fMinus : ∀ j : Fin n, Ω j,
          multiObsQuantumBiProb ham ρ P t fPlus fMinus =
            ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
              (∏ j : Fin n,
                (if eig j (kPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
                  (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
                ((Real.sqrt (ρ_eig (kPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
                ∫ᵛ p, (∏ j : Fin (n + 1),
                  (if p.1 (τ j) = kPlus j then (1 : ℂ) else 0) *
                    (if p.2 (τ j) = kMinus j then (1 : ℂ) else 0))
                  ∂[ContinuousLinearMap.mul ℝ ℂ; 𝒬_γ]) := by
  let U_tup : Fin (n + 1) → (H →L[ℂ] H) :=
    Fin.cons U_ρ (fun j ↦ unitaryPropagator ham 0 (t j) * U_F j)
  have hU_tup : ∀ r, U_tup r ∈ unitary (H →L[ℂ] H) := fun r ↦
    Fin.cases hU_ρ
      (fun j ↦ Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hcont hsa 0 (t j)) (hU_F j)) r
  obtain ⟨V, τ, hV_cont, hV_sa, _, hV_interp⟩ := exists_unitaryPath_interpolating_tuple hU_tup
  have hU0 : U_tup 0 = U_ρ := rfl
  rw [hU0] at hV_interp
  obtain ⟨𝒬_γ, h𝒬_cyl, h𝒬_uniq⟩ := unitaryPath_genericBiProb_extension b hV_cont hV_sa hU_ρ
  have hfun_eq : (fun j : Fin (n + 1) ↦ unitaryPath V U_ρ (τ j : ℝ)) = U_tup := funext hV_interp
  have hcyl_eq : ∀ kPlus kMinus : Fin (n + 1) → ι,
      𝒬_γ { p | ∀ j : Fin (n + 1), p.1 (τ j) = kPlus j ∧ p.2 (τ j) = kMinus j } =
        genericBiProb b U_tup kPlus kMinus := fun kPlus kMinus ↦ by
    rw [h𝒬_cyl n τ kPlus kMinus, hfun_eq]
  have hint_eq : ∀ kPlus kMinus : Fin (n + 1) → ι,
      (∫ᵛ p, (∏ j : Fin (n + 1),
          (if p.1 (τ j) = kPlus j then (1 : ℂ) else 0) *
            (if p.2 (τ j) = kMinus j then (1 : ℂ) else 0))
          ∂[ContinuousLinearMap.mul ℝ ℂ; 𝒬_γ]) =
        genericBiProb b U_tup kPlus kMinus := fun kPlus kMinus ↦ by
    rw [biProbability_extension_integral_delta
      (B := unitaryPathGenericFamily b V U_ρ) h𝒬_cyl n τ kPlus kMinus,
      unitaryPathGenericFamily_apply, hfun_eq]
  refine ⟨V, τ, 𝒬_γ, hV_cont, hV_sa, h𝒬_cyl, h𝒬_uniq,
    fun fPlus fMinus ↦ ?_, fun fPlus fMinus ↦ ?_⟩
  · rw [multiObsQuantumBiProb_eq_sum_genericBiProb b hcont hsa hU_ρ hρ_nonneg hρ_eq hU_F
      eig hP t fPlus fMinus]
    simp_rw [hcyl_eq, U_tup]
  · rw [multiObsQuantumBiProb_eq_sum_genericBiProb b hcont hsa hU_ρ hρ_nonneg hρ_eq hU_F
      eig hP t fPlus fMinus]
    simp_rw [hint_eq, U_tup]

end UnitaryInterpolationAndStitching

end Papers.arxiv_2402_01218
