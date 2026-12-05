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

public import Papers.arxiv_2402_01218.QuantumUniformBound

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Multi-Observable Quantum Bi-Probabilities and Generic Bi-Probabilities

This module formalizes multitime quantum bi-probabilities associated with multiple non-commuting
observables, generic bi-probabilities over unitary operator tuples, the linear decomposition of
multi-observable bi-probabilities into generic bi-probabilities, and the multi-observable
basis-overlap `ℓ¹` bound from Lonigro, Sakuldee, Cywiński, Chruściński, and Szańkowski
(`arXiv:2402.01218v1`).

## Main declarations

- **Multi-observable quantum bi-probabilities and diagonal probabilities**:
  `multiObsQuantumBiProb`, `multiObsQuantumProb`, reduction to single-observable families
  (`multiObsQuantumBiProb_const`, `multiObsQuantumProb_const`), the four bi-probability
  properties (`multiObsQuantumBiProb_sum_eq_one`, `multiObsQuantumBiProb_causality`,
  `multiObsQuantumBiProb_posSemidef`, `multiObsQuantumBiProb_biConsistent`), and the four
  diagonal sequential-measurement properties (`multiObsQuantumProb_nonneg`,
  `multiObsQuantumProb_sum_eq_one`, `norm_multiObsQuantumBiProb_le_sqrt_mul_sqrt`,
  `multiObsQuantumProb_sum_last`, `multiObsQuantumProb_inconsistency`).
- **Generic bi-probabilities, decomposition, and overlap `ℓ¹` bound**: `genericProj`,
  `genericBiProb`, `genericProb`, the overlap product formula (`genericBiProb_eq_prod`),
  causality, positive semidefiniteness, bi-consistency (`genericBiProb_biConsistent`), diagonal
  properties, exact total sum equal to Hilbert-space dimension (`genericBiProb_sum_eq_card`,
  `genericBiProb_sum_ne_one_fin_two`, `normalizedGenericBiProb_sum_eq_one`), the decomposition
  of multi-observable bi-probabilities into generic bi-probabilities
  (`multiObsQuantumBiProb_eq_sum_genericBiProb`), and the transition-overlap `ℓ¹` bound
  (`biProbL1Norm_multiObsQuantumBiProb_le_sq`).

## Source correspondence

- Subsection 4.2 (`\label{subsec:multiple_observables}`, `manuscript.tex` lines 665–738):
  - Multi-observable bi-probability definition and diagonal
    probabilities (`manuscript.tex` lines 675–690): `multiObsQuantumBiProb`,
    `multiObsQuantumProb`, and their bi-probability and diagonal properties.
  - Multi-observable basis-overlap `ℓ¹` estimate (`manuscript.tex` lines 699–720):
    `biProbL1Norm_multiObsQuantumBiProb_le_sq`.
  - Generic bi-probabilities (`manuscript.tex` lines 723–728) and linear decomposition
    (`\label{eq:mulit-obs_bi-prob_decomp}`, `manuscript.tex` lines 731–738): `genericProj`,
    `genericBiProb`, `genericProb`, `multiObsQuantumBiProb_eq_sum_genericBiProb`.

## Formalization Notes

- For `genericBiProb` (`manuscript.tex` lines 723–728), properties `(Q2)`–`(Q4)` and
  `(P2)`–`(P4)` hold verbatim (`genericBiProb_causality`, `genericBiProb_posSemidef`,
  `genericBiProb_biConsistent`, `norm_genericBiProb_le_sqrt_mul_sqrt`, `genericProb_sum_last`,
  `genericProb_inconsistency`), whereas the total sum in `(Q1)` and `(P1)` equals
  `dim H = Fintype.card ι` rather than `1` whenever `dim H ≥ 2` (`genericBiProb_sum_eq_card`,
  `genericProb_sum_eq_card`, with a two-dimensional counterexample to unit normalization in
  `genericBiProb_sum_ne_one_fin_two` and unit-normalized repair in
  `normalizedGenericBiProb_sum_eq_one`). This unnormalized convention matches Eq. (4.11) and
  Eq. (4.14) as written in the source.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open scoped InnerProductSpace ComplexOrder

/-! ### Multi-observable quantum bi-probabilities and diagonal probabilities -/

section MultiObservableBiProb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multitime quantum bi-probability associated with a Hamiltonian `ham`, density operator `ρ`,
time-step-dependent projective measurement family `P`, time tuple `t`, and outcome trajectories
`fPlus` and `fMinus`. -/
def multiObsQuantumBiProb {n : ℕ} {Ω : Fin n → Type*} (ham : ℝ → (H →L[ℂ] H))
    (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ)
    (fPlus fMinus : ∀ j : Fin n, Ω j) : ℂ :=
  LinearMap.trace ℂ H
    (leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) * ρ *
      rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j)))

/-- Unapplied definitional unfolding of `multiObsQuantumBiProb`. -/
theorem multiObsQuantumBiProb_def {n : ℕ} {Ω : Fin n → Type*} (ham : ℝ → (H →L[ℂ] H))
    (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ) :
    multiObsQuantumBiProb ham ρ P t = fun fPlus fMinus ↦
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) * ρ *
          rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j))) := by
  rfl

/-- Evaluation of `multiObsQuantumBiProb` on a pair of outcome trajectories. -/
@[simp] theorem multiObsQuantumBiProb_apply {n : ℕ} {Ω : Fin n → Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H))
    (t : Fin n → ℝ) (fPlus fMinus : ∀ j : Fin n, Ω j) :
    multiObsQuantumBiProb ham ρ P t fPlus fMinus =
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) * ρ *
          rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j))) := by
  rfl

/-- Diagonal multitime sequential-measurement probability for a time-step-dependent family of
projective measurements. -/
def multiObsQuantumProb {n : ℕ} {Ω : Fin n → Type*} (ham : ℝ → (H →L[ℂ] H))
    (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ)
    (f : ∀ j : Fin n, Ω j) : ℂ :=
  multiObsQuantumBiProb ham ρ P t f f

/-- Unapplied definitional unfolding of `multiObsQuantumProb`. -/
theorem multiObsQuantumProb_def {n : ℕ} {Ω : Fin n → Type*} (ham : ℝ → (H →L[ℂ] H))
    (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ) :
    multiObsQuantumProb ham ρ P t = fun f ↦ multiObsQuantumBiProb ham ρ P t f f := by
  rfl

/-- Relation between `multiObsQuantumProb` and the diagonal of `multiObsQuantumBiProb`. -/
theorem multiObsQuantumProb_eq_biProb {n : ℕ} {Ω : Fin n → Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H))
    (t : Fin n → ℝ) (f : ∀ j : Fin n, Ω j) :
    multiObsQuantumProb ham ρ P t f = multiObsQuantumBiProb ham ρ P t f f := by
  rfl

/-- Evaluation of `multiObsQuantumProb` on an outcome trajectory. -/
@[simp] theorem multiObsQuantumProb_apply {n : ℕ} {Ω : Fin n → Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H))
    (t : Fin n → ℝ) (f : ∀ j : Fin n, Ω j) :
    multiObsQuantumProb ham ρ P t f =
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (f j)) * ρ *
          rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (f j))) := by
  rfl

/-- For a constant measurement family, `multiObsQuantumBiProb` reduces to `quantumBiProb`. -/
theorem multiObsQuantumBiProb_const {n : ℕ} {Ω₀ : Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P₀ : Ω₀ →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ)
    (fPlus fMinus : Fin n → Ω₀) :
    multiObsQuantumBiProb ham ρ (fun _ : Fin n ↦ P₀) t fPlus fMinus =
      quantumBiProb ham ρ P₀ t fPlus fMinus := by
  rfl

/-- For a constant measurement family, `multiObsQuantumProb` reduces to `quantumProb`. -/
theorem multiObsQuantumProb_const {n : ℕ} {Ω₀ : Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P₀ : Ω₀ →₀ (H →ₗ[ℂ] H)) (t : Fin n → ℝ)
    (f : Fin n → Ω₀) :
    multiObsQuantumProb ham ρ (fun _ : Fin n ↦ P₀) t f = quantumProb ham ρ P₀ t f := by
  rfl

private lemma sum_leftOrderedFinProd_depPi {M : Type*} [Semiring M] :
    ∀ {n : ℕ} {Ω : Fin n → Type*} [∀ j, Fintype (Ω j)] (A : ∀ j : Fin n, Ω j → M),
      ∑ f : (∀ j, Ω j), leftOrderedFinProd (fun j ↦ A j (f j)) =
        leftOrderedFinProd (fun j ↦ ∑ x : Ω j, A j x)
  | 0, _, _, _ => by simp
  | n + 1, Ω, _, A => by
    rw [← Fintype.sum_equiv (Fin.snocEquiv Ω)
      (fun p ↦ A (Fin.last n) p.1 * leftOrderedFinProd (fun i ↦ A i.castSucc (p.2 i)))
      (fun f ↦ leftOrderedFinProd (fun i ↦ A i (f i)))
      (fun p ↦ by simp [Function.comp_def]), Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_leftOrderedFinProd_depPi (fun i ↦ A i.castSucc)]
    rfl

private lemma sum_rightOrderedFinProd_depPi {M : Type*} [Semiring M] :
    ∀ {n : ℕ} {Ω : Fin n → Type*} [∀ j, Fintype (Ω j)] (A : ∀ j : Fin n, Ω j → M),
      ∑ f : (∀ j, Ω j), rightOrderedFinProd (fun j ↦ A j (f j)) =
        rightOrderedFinProd (fun j ↦ ∑ x : Ω j, A j x)
  | 0, _, _, _ => by simp
  | n + 1, Ω, _, A => by
    rw [← Fintype.sum_equiv (Fin.snocEquiv Ω)
      (fun p ↦ rightOrderedFinProd (fun i ↦ A i.castSucc (p.2 i)) * A (Fin.last n) p.1)
      (fun f ↦ rightOrderedFinProd (fun i ↦ A i (f i)))
      (fun p ↦ by simp [Function.comp_def]), Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_rightOrderedFinProd_depPi (fun i ↦ A i.castSucc)]
    rfl

private lemma inner_self_nonneg_complex' (x : H) : (0 : ℂ) ≤ ⟪x, x⟫_ℂ := by
  rw [Complex.nonneg_iff]
  exact ⟨by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x),
    by simpa using (inner_self_im (𝕜 := ℂ) (x := x)).symm⟩

variable [FiniteDimensional ℂ H]

private lemma trace_mul_rankOne_mul_right' (A B : H →ₗ[ℂ] H) (u : H) :
    LinearMap.trace ℂ H (A * (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) * B) =
      ⟪star B u, A u⟫_ℂ := by
  rw [LinearMap.trace_mul_comm, ← mul_assoc, QuantumInformation.trace_mul_rankOne_self]
  exact (LinearMap.adjoint_inner_left B (A u) u).symm

private lemma exists_multiObsQuantumBiProb_eq_sum_inner {n : ℕ} {Ω : Fin n → Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j)) (t : Fin n → ℝ) :
    ∃ (m : ℕ) (u : Fin m → H), ∀ fPlus fMinus : (∀ j, Ω j),
      multiObsQuantumBiProb ham ρ P t fPlus fMinus =
        ∑ i : Fin m,
          ⟪leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j)) (u i),
           leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) (u i)⟫_ℂ := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ρ.isPositive_toContinuousLinearMap_iff.mpr hρ.isPositive)
  have hρ_eq : ρ = ∑ i : Fin m, (InnerProductSpace.rankOne ℂ (u i) (u i) : H →ₗ[ℂ] H) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hu
  refine ⟨m, u, fun fPlus fMinus ↦ ?_⟩
  rw [multiObsQuantumBiProb_apply, hρ_eq, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_mul_rankOne_mul_right', star_rightOrderedFinProd_of_isSelfAdjoint]
  intro j
  exact ((isProjectiveMeasurement_evolvedProj hcont hsa (hP j) (t j)).isStarProjection
    (fMinus j)).isSelfAdjoint

/-- Normalization of multi-observable quantum bi-probabilities: summing over all pairs of
outcome trajectories yields `1`. -/
theorem multiObsQuantumBiProb_sum_eq_one {n : ℕ} {Ω : Fin n → Type*} [∀ j, Fintype (Ω j)]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j)) (t : Fin n → ℝ) :
    ∑ fPlus : (∀ j, Ω j), ∑ fMinus : (∀ j, Ω j),
      multiObsQuantumBiProb ham ρ P t fPlus fMinus = 1 := by
  have hsum : ∀ j : Fin n, ∑ a : Ω j, evolvedProj ham (P j) (t j) a = 1 := fun j ↦
    (isProjectiveMeasurement_evolvedProj hcont hsa (hP j) (t j)).sum_univ_eq_one
  simp_rw [multiObsQuantumBiProb_apply, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_leftOrderedFinProd_depPi, sum_rightOrderedFinProd_depPi]
  simp_rw [hsum, leftOrderedFinProd_one, rightOrderedFinProd_one, one_mul, mul_one]
  exact hρ.trace_eq_one

/-- Causality of multi-observable quantum bi-probabilities: if the final-time outcomes differ,
the bi-probability vanishes. -/
theorem multiObsQuantumBiProb_causality {n : ℕ} {Ω : Fin (n + 1) → Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : ∀ j : Fin (n + 1), Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement (P (Fin.last n)))
    (t : Fin (n + 1) → ℝ) (fPlus fMinus : ∀ j : Fin (n + 1), Ω j)
    (hne : fPlus (Fin.last n) ≠ fMinus (Fin.last n)) :
    multiObsQuantumBiProb ham ρ P t fPlus fMinus = 0 := by
  rw [multiObsQuantumBiProb_apply, leftOrderedFinProd_succ, rightOrderedFinProd_succ]
  set pPlus := evolvedProj ham (P (Fin.last n)) (t (Fin.last n)) (fPlus (Fin.last n))
  set pMinus := evolvedProj ham (P (Fin.last n)) (t (Fin.last n)) (fMinus (Fin.last n))
  set L' := leftOrderedFinProd ((fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) ∘ Fin.castSucc)
  set R' :=
    rightOrderedFinProd ((fun j ↦ evolvedProj ham (P j) (t j) (fMinus j)) ∘ Fin.castSucc)
  have horth : pMinus * pPlus = 0 :=
    (isProjectiveMeasurement_evolvedProj hcont hsa hP (t (Fin.last n))).mul_eq_zero_of_ne
      hne.symm
  calc
    LinearMap.trace ℂ H (pPlus * L' * ρ * (R' * pMinus))
      = LinearMap.trace ℂ H (pPlus * (L' * ρ * R' * pMinus)) := by simp [mul_assoc]
    _ = LinearMap.trace ℂ H (L' * ρ * R' * (pMinus * pPlus)) := by
        rw [LinearMap.trace_mul_comm]; simp [mul_assoc]
    _ = 0 := by rw [horth, mul_zero, map_zero]

/-- Positive semidefiniteness of the multi-observable quantum bi-probability kernel. -/
theorem multiObsQuantumBiProb_posSemidef {n : ℕ} {Ω : Fin n → Type*} [∀ j, Fintype (Ω j)]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j))
    (t : Fin n → ℝ) (Z : (∀ j, Ω j) → ℂ) :
    0 ≤ ∑ fPlus : (∀ j, Ω j), ∑ fMinus : (∀ j, Ω j),
      Z fPlus * multiObsQuantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus) := by
  obtain ⟨m, u, hu⟩ := exists_multiObsQuantumBiProb_eq_sum_inner hcont hsa hρ hP t
  let L : (∀ j, Ω j) → (H →ₗ[ℂ] H) :=
    fun f ↦ leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (f j))
  have hrew :
      ∑ fPlus : (∀ j, Ω j), ∑ fMinus : (∀ j, Ω j),
        Z fPlus * multiObsQuantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus) =
      ∑ i : Fin m,
        ⟪∑ fMinus : (∀ j, Ω j), Z fMinus • L fMinus (u i),
         ∑ fPlus : (∀ j, Ω j), Z fPlus • L fPlus (u i)⟫_ℂ := by
    calc
      ∑ fPlus : (∀ j, Ω j), ∑ fMinus : (∀ j, Ω j),
          Z fPlus * multiObsQuantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus)
        = ∑ fPlus : (∀ j, Ω j), ∑ fMinus : (∀ j, Ω j), ∑ i : Fin m,
            Z fPlus * ⟪L fMinus (u i), L fPlus (u i)⟫_ℂ * star (Z fMinus) := by
          refine Finset.sum_congr rfl fun fPlus _ ↦ Finset.sum_congr rfl fun fMinus _ ↦ ?_
          rw [hu fPlus fMinus, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ fMinus : (∀ j, Ω j), ∑ fPlus : (∀ j, Ω j),
            (starRingEnd ℂ) (Z fMinus) * (Z fPlus * ⟪L fMinus (u i), L fPlus (u i)⟫_ℂ) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext fMinus; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun fMinus _ ↦
            Finset.sum_congr rfl fun fPlus _ ↦ ?_
          rw [← Complex.star_def]; ring
      _ = ∑ i : Fin m,
            ⟪∑ fMinus : (∀ j, Ω j), Z fMinus • L fMinus (u i),
             ∑ fPlus : (∀ j, Ω j), Z fPlus • L fPlus (u i)⟫_ℂ := by
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [hrew]
  exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg_complex' _

/-- Bi-consistency of multi-observable quantum bi-probabilities: summing both trajectories over
the outcomes at time index `j` removes measurement `P j` and time `t j`. -/
theorem multiObsQuantumBiProb_biConsistent {n : ℕ} {Ω : Fin (n + 1) → Type*}
    [∀ k, Fintype (Ω k)] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : ∀ k : Fin (n + 1), Ω k →₀ (H →ₗ[ℂ] H)}
    (j : Fin (n + 1)) (hP : QuantumInformation.IsProjectiveMeasurement (P j))
    (t : Fin (n + 1) → ℝ) (fPlus fMinus : ∀ i : Fin n, Ω (j.succAbove i)) :
    ∑ a : Ω j, ∑ b : Ω j,
        multiObsQuantumBiProb ham ρ P t (j.insertNth a fPlus) (j.insertNth b fMinus) =
      multiObsQuantumBiProb ham ρ (fun i ↦ P (j.succAbove i)) (t ∘ j.succAbove)
        fPlus fMinus := by
  let APlus : Fin (n + 1) → (H →ₗ[ℂ] H) :=
    Fin.insertNth (α := fun _ ↦ H →ₗ[ℂ] H) j 1
      (fun i ↦ evolvedProj ham (P (j.succAbove i)) (t (j.succAbove i)) (fPlus i))
  let AMinus : Fin (n + 1) → (H →ₗ[ℂ] H) :=
    Fin.insertNth (α := fun _ ↦ H →ₗ[ℂ] H) j 1
      (fun i ↦ evolvedProj ham (P (j.succAbove i)) (t (j.succAbove i)) (fMinus i))
  have hPlus : ∀ a : Ω j,
      (fun k ↦ evolvedProj ham (P k) (t k) (j.insertNth a fPlus k)) =
        Function.update APlus j (evolvedProj ham (P j) (t j) a) := fun a ↦ by
    funext k; refine Fin.succAboveCases j (by simp) (fun i ↦ by simp [APlus, Fin.succAbove_ne]) k
  have hMinus : ∀ b : Ω j,
      (fun k ↦ evolvedProj ham (P k) (t k) (j.insertNth b fMinus k)) =
        Function.update AMinus j (evolvedProj ham (P j) (t j) b) := fun b ↦ by
    funext k; refine Fin.succAboveCases j (by simp) (fun i ↦ by simp [AMinus, Fin.succAbove_ne]) k
  have hsum : ∑ a : Ω j, evolvedProj ham (P j) (t j) a = 1 :=
    (isProjectiveMeasurement_evolvedProj hcont hsa hP (t j)).sum_univ_eq_one
  simp_rw [multiObsQuantumBiProb_apply, hPlus, hMinus, ← map_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_leftOrderedFinProd_update, sum_rightOrderedFinProd_update, hsum,
    leftOrderedFinProd_update_one, rightOrderedFinProd_update_one]
  congr 2
  · congr 1; exact congr_arg leftOrderedFinProd (funext fun i ↦ by simp [APlus])
  · exact congr_arg rightOrderedFinProd (funext fun i ↦ by simp [AMinus])

/-- Diagonal multi-observable quantum probabilities are nonnegative in the complex real-line
order. -/
theorem multiObsQuantumProb_nonneg {n : ℕ} {Ω : Fin n → Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j))
    (t : Fin n → ℝ) (f : ∀ j : Fin n, Ω j) :
    0 ≤ multiObsQuantumProb ham ρ P t f := by
  obtain ⟨m, u, hu⟩ := exists_multiObsQuantumBiProb_eq_sum_inner hcont hsa hρ hP t
  rw [multiObsQuantumProb_eq_biProb, hu]
  exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg_complex' _

/-- Causality of diagonal multi-observable measurements: summing over the final outcome recovers
the preceding marginal sequential probability. -/
theorem multiObsQuantumProb_sum_last {n : ℕ} {Ω : Fin (n + 1) → Type*}
    [Fintype (Ω (Fin.last n))] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : ∀ j : Fin (n + 1), Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement (P (Fin.last n)))
    (t : Fin (n + 1) → ℝ) (f : ∀ i : Fin n, Ω i.castSucc) :
    ∑ a : Ω (Fin.last n), multiObsQuantumProb ham ρ P t (Fin.snoc f a) =
      multiObsQuantumProb ham ρ (fun i ↦ P i.castSucc) (t ∘ Fin.castSucc) f := by
  have hev := isProjectiveMeasurement_evolvedProj hcont hsa hP (t (Fin.last n))
  set L' := leftOrderedFinProd (fun i : Fin n ↦ evolvedProj ham (P i.castSucc) (t i.castSucc) (f i))
  set R' :=
    rightOrderedFinProd (fun i : Fin n ↦ evolvedProj ham (P i.castSucc) (t i.castSucc) (f i))
  have hterm : ∀ a : Ω (Fin.last n),
      multiObsQuantumProb ham ρ P t (Fin.snoc f a) =
        LinearMap.trace ℂ H
          (L' * ρ * R' * evolvedProj ham (P (Fin.last n)) (t (Fin.last n)) a) := fun a ↦ by
    rw [multiObsQuantumProb_apply, leftOrderedFinProd_succ, rightOrderedFinProd_succ]
    simp only [Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]
    set p := evolvedProj ham (P (Fin.last n)) (t (Fin.last n)) a
    calc
      LinearMap.trace ℂ H (p * L' * ρ * (R' * p))
        = LinearMap.trace ℂ H (p * (L' * ρ * R' * p)) := by simp [mul_assoc]
      _ = LinearMap.trace ℂ H (L' * ρ * R' * (p * p)) := by
          rw [LinearMap.trace_mul_comm]; simp [mul_assoc]
      _ = LinearMap.trace ℂ H (L' * ρ * R' * p) := by
          rw [(hev.isStarProjection a).isIdempotentElem.eq]
  simp_rw [hterm, ← map_sum, ← Finset.mul_sum, hev.sum_univ_eq_one, mul_one]
  rfl

/-- Normalization of diagonal multi-observable quantum probabilities: summing over all outcome
trajectories yields `1`. -/
theorem multiObsQuantumProb_sum_eq_one {n : ℕ} {Ω : Fin n → Type*} [∀ j, Fintype (Ω j)]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j)) (t : Fin n → ℝ) :
    ∑ f : (∀ j, Ω j), multiObsQuantumProb ham ρ P t f = 1 := by
  induction n with
  | zero => simp [multiObsQuantumProb_apply, hρ.trace_eq_one]
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv Ω)
      (fun p ↦ multiObsQuantumProb ham ρ P t (Fin.snoc p.2 p.1))
      (fun f ↦ multiObsQuantumProb ham ρ P t f) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [multiObsQuantumProb_sum_last hcont hsa ρ (hP (Fin.last n)) t]
    exact ih (fun i ↦ hP i.castSucc) (t ∘ Fin.castSucc)

/-- Cauchy–Schwarz bound for multi-observable quantum bi-probabilities in terms of their
diagonal sequential probabilities. -/
theorem norm_multiObsQuantumBiProb_le_sqrt_mul_sqrt {n : ℕ} {Ω : Fin n → Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j, QuantumInformation.IsProjectiveMeasurement (P j))
    (t : Fin n → ℝ) (fPlus fMinus : ∀ j : Fin n, Ω j) :
    ‖multiObsQuantumBiProb ham ρ P t fPlus fMinus‖ ≤
      Real.sqrt (multiObsQuantumProb ham ρ P t fPlus).re *
        Real.sqrt (multiObsQuantumProb ham ρ P t fMinus).re := by
  obtain ⟨m, u, hu⟩ := exists_multiObsQuantumBiProb_eq_sum_inner hcont hsa hρ hP t
  let L : (∀ j, Ω j) → (H →ₗ[ℂ] H) :=
    fun f ↦ leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (f j))
  have hdiag : ∀ f : (∀ j, Ω j),
      (multiObsQuantumProb ham ρ P t f).re = ∑ i : Fin m, ‖L f (u i)‖ ^ 2 := fun f ↦ by
    rw [multiObsQuantumProb_eq_biProb, hu f f, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [L] using inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hstep1 :
      ‖multiObsQuantumBiProb ham ρ P t fPlus fMinus‖ ≤
        ∑ i : Fin m, ‖L fMinus (u i)‖ * ‖L fPlus (u i)‖ := by
    rw [hu fPlus fMinus]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ ‖L fMinus (u i)‖) (fun i ↦ ‖L fPlus (u i)‖)
  have hstep2 :
      ∑ i : Fin m, ‖L fMinus (u i)‖ * ‖L fPlus (u i)‖ ≤
        Real.sqrt (∑ i : Fin m, ‖L fMinus (u i)‖ ^ 2) *
          Real.sqrt (∑ i : Fin m, ‖L fPlus (u i)‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc
    ‖multiObsQuantumBiProb ham ρ P t fPlus fMinus‖
      ≤ Real.sqrt (∑ i : Fin m, ‖L fMinus (u i)‖ ^ 2) *
          Real.sqrt (∑ i : Fin m, ‖L fPlus (u i)‖ ^ 2) := hstep1.trans hstep2
    _ = Real.sqrt (multiObsQuantumProb ham ρ P t fPlus).re *
          Real.sqrt (multiObsQuantumProb ham ρ P t fMinus).re := by
        rw [hdiag fPlus, hdiag fMinus, mul_comm]

/-- Measurement inconsistency identity for multi-observable sequential probabilities: the
deviation from classical marginal consistency at step `j` equals the sum of off-diagonal
bi-probabilities at step `j`. -/
theorem multiObsQuantumProb_inconsistency {n : ℕ} {Ω : Fin (n + 1) → Type*}
    (j : Fin (n + 1)) [∀ k, Fintype (Ω k)] [DecidableEq (Ω j)] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : ∀ k : Fin (n + 1), Ω k →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement (P j))
    (t : Fin (n + 1) → ℝ) (f : ∀ i : Fin n, Ω (j.succAbove i)) :
    multiObsQuantumProb ham ρ (fun i ↦ P (j.succAbove i)) (t ∘ j.succAbove) f -
        ∑ a : Ω j, multiObsQuantumProb ham ρ P t (j.insertNth a f) =
      ∑ p ∈ Finset.univ.filter (fun p : Ω j × Ω j ↦ p.1 ≠ p.2),
        multiObsQuantumBiProb ham ρ P t (j.insertNth p.1 f) (j.insertNth p.2 f) := by
  have hbc :
      multiObsQuantumProb ham ρ (fun i ↦ P (j.succAbove i)) (t ∘ j.succAbove) f =
        ∑ p : Ω j × Ω j,
          multiObsQuantumBiProb ham ρ P t (j.insertNth p.1 f) (j.insertNth p.2 f) := by
    rw [multiObsQuantumProb_eq_biProb,
      ← multiObsQuantumBiProb_biConsistent hcont hsa ρ j hP t f f, Fintype.sum_prod_type]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Ω j × Ω j))
    (fun p : Ω j × Ω j ↦ p.1 = p.2)
    (fun p ↦ multiObsQuantumBiProb ham ρ P t (j.insertNth p.1 f) (j.insertNth p.2 f))).symm
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Ω j × Ω j ↦ p.1 = p.2),
          multiObsQuantumBiProb ham ρ P t (j.insertNth p.1 f) (j.insertNth p.2 f) =
        ∑ a : Ω j, multiObsQuantumProb ham ρ P t (j.insertNth a f) := by
    refine Finset.sum_nbij (fun p ↦ p.1) (fun p _ ↦ Finset.mem_univ p.1) ?_ ?_ ?_
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
    · intro a _; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, multiObsQuantumProb_eq_biProb]
  rw [hbc, hsplit, hdiag, add_sub_cancel_left]

end MultiObservableBiProb

/-! ### Generic bi-probabilities, decomposition, and basis-overlap estimates -/

section GenericBiProb

private lemma leftOrderedFinProd_cons {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (x : M) (A : Fin n → M),
      leftOrderedFinProd (Fin.cons x A) = leftOrderedFinProd A * x
  | 0, x, _ => by simp
  | n + 1, x, A => by
    have hcomp :
        (@Fin.cons (n + 1) (fun _ ↦ M) x A) ∘ Fin.castSucc =
          @Fin.cons n (fun _ ↦ M) x (A ∘ Fin.castSucc) := by
      funext i; refine Fin.cases rfl (fun k ↦ ?_) i
      change @Fin.cons (n + 1) (fun _ ↦ M) x A k.succ.castSucc =
        @Fin.cons n (fun _ ↦ M) x (A ∘ Fin.castSucc) k.succ
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
    have hlast : @Fin.cons (n + 1) (fun _ ↦ M) x A (Fin.last (n + 1)) = A (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [leftOrderedFinProd_succ, hlast, hcomp, leftOrderedFinProd_cons x (A ∘ Fin.castSucc),
      ← mul_assoc, ← leftOrderedFinProd_succ]

private lemma rightOrderedFinProd_cons {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (x : M) (A : Fin n → M),
      rightOrderedFinProd (Fin.cons x A) = x * rightOrderedFinProd A
  | 0, x, _ => by simp
  | n + 1, x, A => by
    have hcomp :
        (@Fin.cons (n + 1) (fun _ ↦ M) x A) ∘ Fin.castSucc =
          @Fin.cons n (fun _ ↦ M) x (A ∘ Fin.castSucc) := by
      funext i; refine Fin.cases rfl (fun k ↦ ?_) i
      change @Fin.cons (n + 1) (fun _ ↦ M) x A k.succ.castSucc =
        @Fin.cons n (fun _ ↦ M) x (A ∘ Fin.castSucc) k.succ
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
    have hlast : @Fin.cons (n + 1) (fun _ ↦ M) x A (Fin.last (n + 1)) = A (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [rightOrderedFinProd_succ, hlast, hcomp, rightOrderedFinProd_cons x (A ∘ Fin.castSucc),
      mul_assoc, ← rightOrderedFinProd_succ]

private lemma mapDomain_apply_eq_sum_filter' {ι Ω M : Type*} [Fintype ι] [DecidableEq Ω]
    [AddCommMonoid M] (π : ι → Ω) (P : ι →₀ M) (g : Ω) :
    Finsupp.mapDomain π P g = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = g), P i := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_filter]

private lemma sum_leftOrderedFinProd_ite {R M ι : Type*} [CommSemiring R] [Semiring M]
    [Module R M] [SMulCommClass R M M] [IsScalarTower R M M] [Fintype ι] :
    ∀ {n : ℕ} (p : Fin n → ι → Prop) [∀ j k, Decidable (p j k)] (A : Fin n → ι → M),
      ∑ f : Fin n → ι,
          (∏ j : Fin n, if p j (f j) then (1 : R) else 0) •
            leftOrderedFinProd (fun j ↦ A j (f j)) =
        leftOrderedFinProd (fun j ↦ ∑ k : ι, if p j k then A j k else 0)
  | 0, _, _, _ => by simp
  | n + 1, p, _, A => by
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ι)
    rw [← Fintype.sum_equiv e
      (fun q ↦ (∏ j : Fin (n + 1), if p j (e q j) then (1 : R) else 0) •
        leftOrderedFinProd (fun j ↦ A j (e q j)))
      (fun f ↦ (∏ j : Fin (n + 1), if p j (f j) then (1 : R) else 0) •
        leftOrderedFinProd (fun j ↦ A j (f j)))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep : ∀ (a : ι) (g : Fin n → ι),
        (∏ j : Fin (n + 1), if p j (e (a, g) j) then (1 : R) else 0) •
            leftOrderedFinProd (fun j ↦ A j (e (a, g) j)) =
          (if p (Fin.last n) a then A (Fin.last n) a else 0) *
            ((∏ i : Fin n, if p i.castSucc (g i) then (1 : R) else 0) •
              leftOrderedFinProd (fun i ↦ A i.castSucc (g i))) := fun a g ↦ by
      rw [Fin.prod_univ_castSucc, leftOrderedFinProd_succ]
      simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_def]
      split_ifs
      · rw [mul_one, mul_smul_comm]
      · simp
    simp_rw [hstep, ← Finset.sum_mul_sum,
      sum_leftOrderedFinProd_ite (fun i k ↦ p i.castSucc k) (fun i k ↦ A i.castSucc k),
      leftOrderedFinProd_succ, Function.comp_def]

private lemma sum_rightOrderedFinProd_ite {R M ι : Type*} [CommSemiring R] [Semiring M]
    [Module R M] [SMulCommClass R M M] [IsScalarTower R M M] [Fintype ι] :
    ∀ {n : ℕ} (p : Fin n → ι → Prop) [∀ j k, Decidable (p j k)] (A : Fin n → ι → M),
      ∑ f : Fin n → ι,
          (∏ j : Fin n, if p j (f j) then (1 : R) else 0) •
            rightOrderedFinProd (fun j ↦ A j (f j)) =
        rightOrderedFinProd (fun j ↦ ∑ k : ι, if p j k then A j k else 0)
  | 0, _, _, _ => by simp
  | n + 1, p, _, A => by
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ι)
    rw [← Fintype.sum_equiv e
      (fun q ↦ (∏ j : Fin (n + 1), if p j (e q j) then (1 : R) else 0) •
        rightOrderedFinProd (fun j ↦ A j (e q j)))
      (fun f ↦ (∏ j : Fin (n + 1), if p j (f j) then (1 : R) else 0) •
        rightOrderedFinProd (fun j ↦ A j (f j)))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ (g : Fin n → ι) (a : ι),
        (∏ j : Fin (n + 1), if p j (e (a, g) j) then (1 : R) else 0) •
            rightOrderedFinProd (fun j ↦ A j (e (a, g) j)) =
          ((∏ i : Fin n, if p i.castSucc (g i) then (1 : R) else 0) •
              rightOrderedFinProd (fun i ↦ A i.castSucc (g i))) *
            (if p (Fin.last n) a then A (Fin.last n) a else 0) := fun g a ↦ by
      rw [Fin.prod_univ_castSucc, rightOrderedFinProd_succ]
      simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_def]
      split_ifs
      · rw [mul_one, smul_mul_assoc]
      · simp
    simp_rw [hstep, ← Finset.sum_mul_sum,
      sum_rightOrderedFinProd_ite (fun i k ↦ p i.castSucc k) (fun i k ↦ A i.castSucc k),
      rightOrderedFinProd_succ, Function.comp_def]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma leftOrderedFinProd_rankOne_vec :
    ∀ {n : ℕ} (v : Fin (n + 1) → H),
      leftOrderedFinProd
          (fun j ↦ (InnerProductSpace.rankOne ℂ (v j) (v j) : H →ₗ[ℂ] H)) =
        (∏ j : Fin n, ⟪v j.succ, v j.castSucc⟫_ℂ) •
          (InnerProductSpace.rankOne ℂ (v (Fin.last n)) (v 0) : H →ₗ[ℂ] H)
  | 0, v => by simp [Fin.last_zero]
  | n + 1, v => by
    have ih := leftOrderedFinProd_rankOne_vec (v ∘ Fin.castSucc)
    apply LinearMap.ext; intro x
    rw [leftOrderedFinProd_succ, mul_apply_eq_comp]
    change (InnerProductSpace.rankOne ℂ (v (Fin.last (n + 1))) (v (Fin.last (n + 1))) : H →ₗ[ℂ] H)
      ((leftOrderedFinProd
          (fun j ↦ (InnerProductSpace.rankOne ℂ ((v ∘ Fin.castSucc) j)
            ((v ∘ Fin.castSucc) j) : H →ₗ[ℂ] H))) x) = _
    rw [ih, Fin.prod_univ_castSucc]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, map_smul, Function.comp_apply, Fin.castSucc_zero,
      smul_smul, Fin.succ_castSucc, Fin.succ_last]
    congr 1; ring

variable [FiniteDimensional ℂ H]

/-- Rank-1 operator `U |b_k⟩⟨b_k| U*` obtained by conjugating the `k`-th basis projector of an
orthonormal basis `b` by a continuous linear endomorphism `U`. -/
def genericProj {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (U : H →L[ℂ] H) (k : ι) :
    H →ₗ[ℂ] H :=
  U.toLinearMap * (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) *
    (star U).toLinearMap

/-- Unapplied definitional unfolding of `genericProj`. -/
theorem genericProj_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (U : H →L[ℂ] H) :
    genericProj b U = fun k ↦
      U.toLinearMap * (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) *
        (star U).toLinearMap := by
  rfl

/-- Operator-product unfolding of `genericProj b U k`. -/
theorem genericProj_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (U : H →L[ℂ] H)
    (k : ι) :
    genericProj b U k =
      U.toLinearMap * (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) *
        (star U).toLinearMap := by
  rfl

/-- Identification of `genericProj b U k` with the rank-1 operator onto `U (b k)`. -/
theorem genericProj_eq_rankOne {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (U : H →L[ℂ] H) (k : ι) :
    genericProj b U k =
      (InnerProductSpace.rankOne ℂ (U (b k)) (U (b k)) : H →ₗ[ℂ] H) := by
  apply LinearMap.ext; intro x
  rw [genericProj_eq]
  change U (((InnerProductSpace.rankOne ℂ (b k) (b k)) ((ContinuousLinearMap.adjoint U) x))) =
    (InnerProductSpace.rankOne ℂ (U (b k)) (U (b k))) x
  simp only [InnerProductSpace.rankOne_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Action of `genericProj b U k` on a vector `x : H`. -/
@[simp] theorem genericProj_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (U : H →L[ℂ] H) (k : ι) (x : H) :
    genericProj b U k x = ⟪U (b k), x⟫_ℂ • U (b k) := by
  rw [genericProj_eq_rankOne]; rfl

/-- Generic bi-probability associated with an orthonormal basis `b` and a `Fin (n + 1)`-tuple of
operators `U`. -/
def genericBiProb {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {n : ℕ}
    (U : Fin (n + 1) → (H →L[ℂ] H)) (kPlus kMinus : Fin (n + 1) → ι) : ℂ :=
  (if kPlus (Fin.last n) = kMinus (Fin.last n) then 1 else 0) *
    (if kPlus 0 = kMinus 0 then 1 else 0) *
    LinearMap.trace ℂ H
      (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kPlus j)) *
        rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j)))

/-- Unapplied definitional unfolding of `genericBiProb`. -/
theorem genericBiProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H)) :
    genericBiProb b U = fun kPlus kMinus ↦
      (if kPlus (Fin.last n) = kMinus (Fin.last n) then 1 else 0) *
        (if kPlus 0 = kMinus 0 then 1 else 0) *
        LinearMap.trace ℂ H
          (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kPlus j)) *
            rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) := by
  rfl

/-- Evaluation of `genericBiProb` on a pair of index tuples. -/
@[simp] theorem genericBiProb_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H))
    (kPlus kMinus : Fin (n + 1) → ι) :
    genericBiProb b U kPlus kMinus =
      (if kPlus (Fin.last n) = kMinus (Fin.last n) then 1 else 0) *
        (if kPlus 0 = kMinus 0 then 1 else 0) *
        LinearMap.trace ℂ H
          (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kPlus j)) *
            rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) := by
  rfl

/-- Diagonal generic probability `genericBiProb b U k k`. -/
def genericProb {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {n : ℕ}
    (U : Fin (n + 1) → (H →L[ℂ] H)) (k : Fin (n + 1) → ι) : ℂ :=
  genericBiProb b U k k

/-- Unapplied definitional unfolding of `genericProb`. -/
theorem genericProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H)) :
    genericProb b U = fun k ↦ genericBiProb b U k k := by
  rfl

/-- Relation between `genericProb` and the diagonal of `genericBiProb`. -/
theorem genericProb_eq_biProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H))
    (k : Fin (n + 1) → ι) :
    genericProb b U k = genericBiProb b U k k := by
  rfl

/-- Evaluation of `genericProb` on an index tuple `k`. -/
@[simp] theorem genericProb_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H))
    (k : Fin (n + 1) → ι) :
    genericProb b U k =
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ genericProj b (U j) (k j)) *
          rightOrderedFinProd (fun j ↦ genericProj b (U j) (k j))) := by
  simp [genericProb_eq_biProb]

private lemma unitary_inner_eq {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (x y : H) :
    ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  calc
    ⟪U x, U y⟫_ℂ = ⟪x, (star U * U) y⟫_ℂ := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, y⟫_ℂ := by rw [(Unitary.mem_iff.mp hU).1]; rfl

private lemma isSelfAdjoint_genericProj {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (U : H →L[ℂ] H) (k : ι) :
    IsSelfAdjoint (genericProj b U k) := by
  rw [isSelfAdjoint_iff, genericProj_eq_rankOne, ← toLinearMap_star,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

private lemma isProjectiveMeasurement_genericProj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    QuantumInformation.IsProjectiveMeasurement
      (Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b U k) := by
  classical
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun k ↦ ⟨?_, isSelfAdjoint_genericProj b U k⟩, fun i j hij ↦ ?_, ?_⟩
  · apply LinearMap.ext; intro x
    change genericProj b U k (genericProj b U k x) = genericProj b U k x
    rw [genericProj_apply, genericProj_apply, inner_smul_right, unitary_inner_eq hU,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    norm_num
  · apply LinearMap.ext; intro x
    change genericProj b U i (genericProj b U j x) = 0
    rw [genericProj_apply, genericProj_apply, inner_smul_right, unitary_inner_eq hU,
      b.orthonormal.2 hij, mul_zero, zero_smul]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply LinearMap.ext; intro x
    have hsum : ∑ k : ι, (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) = 1 := by
      apply LinearMap.ext; intro y
      have hc := congr_arg ContinuousLinearMap.toLinearMap b.sum_rankOne_eq_id
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hc y
    have hid :
        (∑ k : ι, (Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b U i) k) =
          U.toLinearMap * 1 * (star U).toLinearMap := by
      have happly : ∀ k : ι,
          (Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b U i) k = genericProj b U k :=
        fun _ ↦ rfl
      simp_rw [happly, genericProj_eq, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    rw [hid, mul_one]
    change (U * star U) x = x
    rw [(Unitary.mem_iff.mp hU).2]; rfl

private lemma trace_rankOne_mul_rankOne (u₁ w₁ u₂ w₂ : H) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ u₁ w₁ : H →ₗ[ℂ] H) *
          (InnerProductSpace.rankOne ℂ u₂ w₂ : H →ₗ[ℂ] H)) =
      ⟪w₂, u₁⟫_ℂ * ⟪w₁, u₂⟫_ℂ := by
  have hcomp :
      (InnerProductSpace.rankOne ℂ u₁ w₁ : H →ₗ[ℂ] H) *
          (InnerProductSpace.rankOne ℂ u₂ w₂ : H →ₗ[ℂ] H) =
        ⟪w₁, u₂⟫_ℂ • (InnerProductSpace.rankOne ℂ u₁ w₂ : H →ₗ[ℂ] H) := by
    apply LinearMap.ext; intro x
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, map_smul, smul_smul]
    rw [mul_comm]
  rw [hcomp, map_smul, smul_eq_mul, mul_comm]
  congr 1
  let e := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  have hdiag : ∀ i,
      LinearMap.toMatrix e.toBasis e.toBasis
          (InnerProductSpace.rankOne ℂ u₁ w₂ : H →ₗ[ℂ] H) i i =
        ⟪w₂, e i⟫_ℂ * ⟪e i, u₁⟫_ℂ := fun i ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp [InnerProductSpace.rankOne_apply, inner_smul_right]
  simp_rw [Matrix.diag_apply, hdiag]
  conv_rhs => rw [← e.sum_repr' u₁]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]

/-- Explicit overlap product formula for generic bi-probabilities of unitary operator tuples. -/
theorem genericBiProb_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (kPlus kMinus : Fin (n + 1) → ι) :
    genericBiProb b U kPlus kMinus =
      (if kPlus (Fin.last n) = kMinus (Fin.last n) then 1 else 0) *
        (if kPlus 0 = kMinus 0 then 1 else 0) *
        ∏ j : Fin n,
          (⟪b (kPlus j.succ), (star (U j.succ) * U j.castSucc) (b (kPlus j.castSucc))⟫_ℂ *
            star ⟪b (kMinus j.succ),
              (star (U j.succ) * U j.castSucc) (b (kMinus j.castSucc))⟫_ℂ) := by
  have hR :
      rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j)) =
        star (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) :=
    (star_leftOrderedFinProd_of_isSelfAdjoint fun j ↦ isSelfAdjoint_genericProj b (U j) _).symm
  simp_rw [genericBiProb_apply, hR, genericProj_eq_rankOne]
  rw [leftOrderedFinProd_rankOne_vec (fun j ↦ U j (b (kPlus j))),
    leftOrderedFinProd_rankOne_vec (fun j ↦ U j (b (kMinus j))),
    star_smul, ← toLinearMap_star, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne, smul_mul_smul_comm, map_smul, smul_eq_mul,
    trace_rankOne_mul_rankOne, unitary_inner_eq (hU (Fin.last n)), unitary_inner_eq (hU 0),
    star_prod, ← Finset.prod_mul_distrib]
  have hadj : ∀ (j : Fin n) (k : Fin (n + 1) → ι),
      ⟪U j.succ (b (k j.succ)), U j.castSucc (b (k j.castSucc))⟫_ℂ =
        ⟪b (k j.succ), (star (U j.succ) * U j.castSucc) (b (k j.castSucc))⟫_ℂ := fun j k ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hadj]
  split_ifs with hlast h0
  · rw [hlast, h0, inner_self_eq_norm_sq_to_K, b.orthonormal.1, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1]
    norm_num
  · simp
  · simp
  · simp

private lemma genericBiProb_eq_trace_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (kPlus kMinus : Fin (n + 1) → ι) :
    genericBiProb b U kPlus kMinus =
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kPlus j)) *
          rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) := by
  have hR :
      rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j)) =
        star (leftOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) :=
    (star_leftOrderedFinProd_of_isSelfAdjoint fun j ↦ isSelfAdjoint_genericProj b (U j) _).symm
  rw [genericBiProb_eq_prod b hU, hR]
  simp_rw [genericProj_eq_rankOne]
  rw [leftOrderedFinProd_rankOne_vec (fun j ↦ U j (b (kPlus j))),
    leftOrderedFinProd_rankOne_vec (fun j ↦ U j (b (kMinus j))),
    star_smul, ← toLinearMap_star, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne, smul_mul_smul_comm, map_smul, smul_eq_mul,
    trace_rankOne_mul_rankOne, unitary_inner_eq (hU (Fin.last n)), unitary_inner_eq (hU 0),
    star_prod, ← Finset.prod_mul_distrib]
  have hadj : ∀ (j : Fin n) (k : Fin (n + 1) → ι),
      ⟪U j.succ (b (k j.succ)), U j.castSucc (b (k j.castSucc))⟫_ℂ =
        ⟪b (k j.succ), (star (U j.succ) * U j.castSucc) (b (k j.castSucc))⟫_ℂ := fun j k ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hadj]
  have hb_last :
      ⟪b (kMinus (Fin.last n)), b (kPlus (Fin.last n))⟫_ℂ =
        if kPlus (Fin.last n) = kMinus (Fin.last n) then 1 else 0 := by
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; norm_num
    · exact b.orthonormal.2 (Ne.symm h)
  have hb_zero :
      ⟪b (kPlus 0), b (kMinus 0)⟫_ℂ = if kPlus 0 = kMinus 0 then 1 else 0 := by
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; norm_num
    · exact b.orthonormal.2 h
  rw [hb_last, hb_zero]
  ring

private lemma evolvedProj_zero_eq {Ω : Type*} (P : Ω →₀ (H →ₗ[ℂ] H)) (x : Ω) :
    evolvedProj (0 : ℝ → (H →L[ℂ] H)) P 0 x = P x := by
  have h1 : unitaryPropagator (0 : ℝ → (H →L[ℂ] H)) 0 0 = 1 :=
    unitaryPropagator_self continuous_const 0
  simp [evolvedProj_apply, h1]

private lemma genericBiProb_eq_multiObs_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (kPlus kMinus : Fin (n + 1) → ι) :
    genericBiProb b U kPlus kMinus =
      multiObsQuantumBiProb (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
        (fun j ↦ Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U j) k)
        (fun _ ↦ 0) kPlus kMinus := by
  rw [genericBiProb_eq_trace_of_unitary b hU, multiObsQuantumBiProb_apply, mul_one]
  simp_rw [evolvedProj_zero_eq]
  rfl

/-- Causality of generic bi-probabilities: if the final indices differ, `genericBiProb`
vanishes. -/
theorem genericBiProb_causality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} (U : Fin (n + 1) → (H →L[ℂ] H))
    (kPlus kMinus : Fin (n + 1) → ι) (hne : kPlus (Fin.last n) ≠ kMinus (Fin.last n)) :
    genericBiProb b U kPlus kMinus = 0 := by
  simp [hne]

/-- Positive semidefiniteness of generic bi-probabilities for unitary operator tuples. -/
theorem genericBiProb_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (Z : (Fin (n + 1) → ι) → ℂ) :
    0 ≤ ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
      Z kPlus * genericBiProb b U kPlus kMinus * star (Z kMinus) := by
  let L : (Fin (n + 1) → ι) → (H →ₗ[ℂ] H) :=
    fun k ↦ leftOrderedFinProd (fun j ↦ genericProj b (U j) (k j))
  have hid : (1 : H →ₗ[ℂ] H) =
      ∑ i : ι, (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
    apply LinearMap.ext; intro y
    have hc := congr_arg ContinuousLinearMap.toLinearMap b.sum_rankOne_eq_id
    simpa [LinearMap.sum_apply] using (LinearMap.congr_fun hc y).symm
  have hinner : ∀ kPlus kMinus : Fin (n + 1) → ι,
      genericBiProb b U kPlus kMinus = ∑ i : ι, ⟪L kMinus (b i), L kPlus (b i)⟫_ℂ := by
    intro kPlus kMinus
    rw [genericBiProb_eq_trace_of_unitary b hU]
    change LinearMap.trace ℂ H (L kPlus * 1 *
      rightOrderedFinProd (fun j ↦ genericProj b (U j) (kMinus j))) = _
    rw [hid, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trace_mul_rankOne_mul_right',
      star_rightOrderedFinProd_of_isSelfAdjoint fun j ↦ isSelfAdjoint_genericProj b (U j) _]
  have hrew :
      ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
        Z kPlus * genericBiProb b U kPlus kMinus * star (Z kMinus) =
      ∑ i : ι,
        ⟪∑ kMinus : Fin (n + 1) → ι, Z kMinus • L kMinus (b i),
         ∑ kPlus : Fin (n + 1) → ι, Z kPlus • L kPlus (b i)⟫_ℂ := by
    calc
      ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
          Z kPlus * genericBiProb b U kPlus kMinus * star (Z kMinus)
        = ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι, ∑ i : ι,
            Z kPlus * ⟪L kMinus (b i), L kPlus (b i)⟫_ℂ * star (Z kMinus) := by
          refine Finset.sum_congr rfl fun kPlus _ ↦ Finset.sum_congr rfl fun kMinus _ ↦ ?_
          rw [hinner kPlus kMinus, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : ι, ∑ kMinus : Fin (n + 1) → ι, ∑ kPlus : Fin (n + 1) → ι,
            (starRingEnd ℂ) (Z kMinus) * (Z kPlus * ⟪L kMinus (b i), L kPlus (b i)⟫_ℂ) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext kMinus; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun kMinus _ ↦
            Finset.sum_congr rfl fun kPlus _ ↦ ?_
          rw [← Complex.star_def]; ring
      _ = ∑ i : ι,
            ⟪∑ kMinus : Fin (n + 1) → ι, Z kMinus • L kMinus (b i),
             ∑ kPlus : Fin (n + 1) → ι, Z kPlus • L kPlus (b i)⟫_ℂ := by
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [hrew]
  exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg_complex' _

/-- Bi-consistency of generic bi-probabilities: marginalizing both index tuples at slot `j`
drops the `j`-th unitary operator `U j`. -/
theorem genericBiProb_biConsistent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 2) → (H →L[ℂ] H)}
    (hU : ∀ r, U r ∈ unitary (H →L[ℂ] H)) (j : Fin (n + 2))
    (kPlus kMinus : Fin (n + 1) → ι) :
    ∑ a : ι, ∑ c : ι,
        genericBiProb b U (Fin.insertNth j a kPlus) (Fin.insertNth j c kMinus) =
      genericBiProb b (U ∘ j.succAbove) kPlus kMinus := by
  have h1 : ∀ a c : ι,
      genericBiProb b U (Fin.insertNth j a kPlus) (Fin.insertNth j c kMinus) =
        multiObsQuantumBiProb (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U r) k)
          (fun _ ↦ 0) (j.insertNth a kPlus) (j.insertNth c kMinus) :=
    fun a c ↦ genericBiProb_eq_multiObs_zero b hU _ _
  have h2 := genericBiProb_eq_multiObs_zero b (U := U ∘ j.succAbove)
    (fun i ↦ hU (j.succAbove i)) kPlus kMinus
  simp_rw [h1, h2]
  exact multiObsQuantumBiProb_biConsistent (Ω := fun _ ↦ ι) continuous_const
    (fun _ ↦ IsSelfAdjoint.zero _) (1 : H →ₗ[ℂ] H) j
    (isProjectiveMeasurement_genericProj b (hU j)) (fun _ ↦ 0) kPlus kMinus

/-- Diagonal generic probabilities of unitary operator tuples are nonnegative in the complex
real-line order. -/
theorem genericProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (k : Fin (n + 1) → ι) :
    0 ≤ genericProb b U k := by
  rw [genericProb_eq_biProb, genericBiProb_eq_prod b hU]
  simp only [↓reduceIte, mul_one, one_mul]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
  exact ⟨by simpa using Complex.normSq_nonneg _, by simp⟩

/-- Cauchy–Schwarz bound for generic bi-probabilities in terms of their diagonal parts. -/
theorem norm_genericBiProb_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) (kPlus kMinus : Fin (n + 1) → ι) :
    ‖genericBiProb b U kPlus kMinus‖ ≤
      Real.sqrt (genericProb b U kPlus).re * Real.sqrt (genericProb b U kMinus).re := by
  have hdiag : ∀ k : Fin (n + 1) → ι,
      Real.sqrt (genericProb b U k).re =
        ∏ j : Fin n,
          ‖⟪b (k j.succ), (star (U j.succ) * U j.castSucc) (b (k j.castSucc))⟫_ℂ‖ := by
    intro k
    have hprod_re :
        (genericProb b U k).re =
          (∏ j : Fin n,
            ‖⟪b (k j.succ), (star (U j.succ) * U j.castSucc) (b (k j.castSucc))⟫_ℂ‖) ^ 2 := by
      rw [genericProb_eq_biProb, genericBiProb_eq_prod b hU]
      simp only [↓reduceIte, one_mul]
      have hcast : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hcast, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_pow]
    rw [hprod_re, Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [hdiag kPlus, hdiag kMinus, genericBiProb_eq_prod b hU, norm_mul, norm_mul, norm_prod]
  simp_rw [norm_mul, norm_star, Finset.prod_mul_distrib]
  have hite :
      ‖if kPlus (Fin.last n) = kMinus (Fin.last n) then (1 : ℂ) else 0‖ *
          ‖if kPlus 0 = kMinus 0 then (1 : ℂ) else 0‖ ≤ 1 := by
    split_ifs <;> simp
  have hprod_nonneg :
      0 ≤ (∏ j : Fin n,
            ‖⟪b (kPlus j.succ),
              (star (U j.succ) * U j.castSucc) (b (kPlus j.castSucc))⟫_ℂ‖) *
          ∏ j : Fin n,
            ‖⟪b (kMinus j.succ),
              (star (U j.succ) * U j.castSucc) (b (kMinus j.castSucc))⟫_ℂ‖ :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hite hprod_nonneg).trans_eq (one_mul _)

/-- Causality of diagonal generic probabilities: summing over the last index drops the final
unitary operator. -/
theorem genericProb_sum_last {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 2) → (H →L[ℂ] H)}
    (hU : ∀ r, U r ∈ unitary (H →L[ℂ] H)) (k : Fin (n + 1) → ι) :
    ∑ a : ι, genericProb b U (Fin.snoc k a) = genericProb b (U ∘ Fin.castSucc) k := by
  have h1 : ∀ a : ι,
      genericProb b U (Fin.snoc k a) =
        multiObsQuantumProb (Ω := fun _ ↦ ι) (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r) i)
          (fun _ ↦ 0) (Fin.snoc (α := fun _ ↦ ι) k a) := fun a ↦ by
    rw [genericProb_eq_biProb, genericBiProb_eq_multiObs_zero b hU,
      ← multiObsQuantumProb_eq_biProb]
  have h2 :
      genericProb b (U ∘ Fin.castSucc) k =
        multiObsQuantumProb (Ω := fun _ ↦ ι) (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r.castSucc) i)
          ((fun _ : Fin (n + 2) ↦ (0 : ℝ)) ∘ Fin.castSucc) k := by
    rw [genericProb_eq_biProb,
      genericBiProb_eq_multiObs_zero b (U := U ∘ Fin.castSucc) (fun i ↦ hU i.castSucc),
      ← multiObsQuantumProb_eq_biProb]
    rfl
  simp_rw [h1, h2]
  exact multiObsQuantumProb_sum_last (Ω := fun _ ↦ ι)
    (P := fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r) i)
    continuous_const (fun _ ↦ IsSelfAdjoint.zero _) (1 : H →ₗ[ℂ] H)
    (isProjectiveMeasurement_genericProj b (hU (Fin.last (n + 1)))) (fun _ ↦ 0) k

/-- Measurement inconsistency identity for diagonal generic probabilities. -/
theorem genericProb_inconsistency {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 2) → (H →L[ℂ] H)}
    (hU : ∀ r, U r ∈ unitary (H →L[ℂ] H)) (j : Fin (n + 2)) (k : Fin (n + 1) → ι) :
    genericProb b (U ∘ j.succAbove) k -
        ∑ a : ι, genericProb b U (Fin.insertNth j a k) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2),
        genericBiProb b U (Fin.insertNth j p.1 k) (Fin.insertNth j p.2 k) := by
  have h0 :
      genericProb b (U ∘ j.succAbove) k =
        multiObsQuantumProb (Ω := fun _ ↦ ι) (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U (j.succAbove r)) i)
          ((fun _ : Fin (n + 2) ↦ (0 : ℝ)) ∘ j.succAbove) k := by
    rw [genericProb_eq_biProb,
      genericBiProb_eq_multiObs_zero b (U := U ∘ j.succAbove) (fun i ↦ hU (j.succAbove i)),
      ← multiObsQuantumProb_eq_biProb]
    rfl
  have h1 : ∀ a : ι,
      genericProb b U (Fin.insertNth j a k) =
        multiObsQuantumProb (Ω := fun _ ↦ ι) (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r) i)
          (fun _ ↦ 0) (j.insertNth (α := fun _ ↦ ι) a k) := fun a ↦ by
    rw [genericProb_eq_biProb, genericBiProb_eq_multiObs_zero b hU,
      ← multiObsQuantumProb_eq_biProb]
  have h2 : ∀ p : ι × ι,
      genericBiProb b U (Fin.insertNth j p.1 k) (Fin.insertNth j p.2 k) =
        multiObsQuantumBiProb (Ω := fun _ ↦ ι) (0 : ℝ → (H →L[ℂ] H)) (1 : H →ₗ[ℂ] H)
          (fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r) i)
          (fun _ ↦ 0) (j.insertNth (α := fun _ ↦ ι) p.1 k)
          (j.insertNth (α := fun _ ↦ ι) p.2 k) := fun p ↦
    genericBiProb_eq_multiObs_zero b hU _ _
  simp_rw [h0, h1, h2]
  exact multiObsQuantumProb_inconsistency (Ω := fun _ ↦ ι) j continuous_const
    (fun _ ↦ IsSelfAdjoint.zero _) (1 : H →ₗ[ℂ] H)
    (P := fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ genericProj b (U r) i)
    (isProjectiveMeasurement_genericProj b (hU j)) (fun _ ↦ 0) k

/-- Total sum of generic bi-probabilities over all pairs of index tuples equals `Fintype.card ι`
(the Hilbert-space dimension). -/
theorem genericBiProb_sum_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) :
    ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
      genericBiProb b U kPlus kMinus = (Fintype.card ι : ℂ) := by
  have hsum : ∀ j : Fin (n + 1), ∑ a : ι, genericProj b (U j) a = 1 := fun j ↦
    (isProjectiveMeasurement_genericProj b (hU j)).sum_univ_eq_one
  simp_rw [genericBiProb_eq_trace_of_unitary b hU, ← map_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_leftOrderedFinProd_pi, sum_rightOrderedFinProd_pi, hsum,
    leftOrderedFinProd_one, rightOrderedFinProd_one, mul_one]
  rw [LinearMap.trace_one, Module.finrank_eq_card_basis b.toBasis]

/-- Total sum of diagonal generic probabilities over all index tuples equals `Fintype.card ι`. -/
theorem genericProb_sum_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) :
    ∑ k : Fin (n + 1) → ι, genericProb b U k = (Fintype.card ι : ℂ) := by
  induction n with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
      (fun k ↦ genericProb b U k) (fun a ↦ genericProb b U (fun _ ↦ a))
      (fun k ↦ congr_arg (genericProb b U) (funext fun i ↦ congr_arg k (Subsingleton.elim i 0)))]
    have h1 : ∀ a : ι, genericProb b U (fun _ ↦ a) = 1 := fun a ↦ by
      rw [genericProb_eq_biProb, genericBiProb_eq_prod b hU]; simp
    simp_rw [h1]
    simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι))
      (fun p ↦ genericProb b U (Fin.snoc p.2 p.1))
      (fun k ↦ genericProb b U k) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    have hlast : ∀ g : Fin (n + 1) → ι,
        ∑ a : ι, genericProb b U (Fin.snoc g a) = genericProb b (U ∘ Fin.castSucc) g :=
      genericProb_sum_last b hU
    simp_rw [hlast]
    exact ih (fun i ↦ hU i.castSucc)

/-- Two-dimensional genuine-carrier counterexample to unit normalization of `genericBiProb`:
on `EuclideanSpace ℂ (Fin 2)` with the standard orthonormal basis and identity unitary, the
total sum of `genericBiProb` equals `2`, hence is not equal to `1`. -/
theorem genericBiProb_sum_ne_one_fin_two :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let U : Fin 1 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun _ ↦ 1
    (∑ kPlus : Fin 1 → Fin 2, ∑ kMinus : Fin 1 → Fin 2, genericBiProb b U kPlus kMinus = 2) ∧
      (∑ kPlus : Fin 1 → Fin 2, ∑ kMinus : Fin 1 → Fin 2,
        genericBiProb b U kPlus kMinus ≠ 1) := by
  intro b U
  have hsum :
      ∑ kPlus : Fin 1 → Fin 2, ∑ kMinus : Fin 1 → Fin 2, genericBiProb b U kPlus kMinus = 2 := by
    simpa using genericBiProb_sum_eq_card b (U := U) (fun _ ↦ Submonoid.one_mem _)
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- Rescaling `genericBiProb` by `(Fintype.card ι)⁻¹` on a nonempty basis restores unit total
sum. -/
theorem normalizedGenericBiProb_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {U : Fin (n + 1) → (H →L[ℂ] H)}
    (hU : ∀ j, U j ∈ unitary (H →L[ℂ] H)) :
    ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
      (Fintype.card ι : ℂ)⁻¹ * genericBiProb b U kPlus kMinus = 1 := by
  simp_rw [← Finset.mul_sum, genericBiProb_sum_eq_card b hU]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Linear decomposition of any multi-observable quantum bi-probability into a weighted sum of
generic bi-probabilities indexed by the eigenbasis trajectories of the initial state and
sequential observables. -/
theorem multiObsQuantumBiProb_eq_sum_genericBiProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {Ω : Fin n → Type*} [∀ j, DecidableEq (Ω j)]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {U_ρ : H →L[ℂ] H} (hU_ρ : U_ρ ∈ unitary (H →L[ℂ] H))
    {ρ_eig : ι → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ_eig k)
    {ρ : H →ₗ[ℂ] H} (hρ_eq : ρ = ∑ k : ι, (ρ_eig k : ℂ) • genericProj b U_ρ k)
    {U_F : Fin n → (H →L[ℂ] H)} (hU_F : ∀ j, U_F j ∈ unitary (H →L[ℂ] H))
    (eig : ∀ j : Fin n, ι → Ω j)
    {P : ∀ j : Fin n, Ω j →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j,
      P j = Finsupp.mapDomain (eig j)
        (Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U_F j) k))
    (t : Fin n → ℝ) (fPlus fMinus : ∀ j : Fin n, Ω j) :
    multiObsQuantumBiProb ham ρ P t fPlus fMinus =
      ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
        (∏ j : Fin n,
          (if eig j (kPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
            (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
          ((Real.sqrt (ρ_eig (kPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
          genericBiProb b
            (Fin.cons U_ρ (fun j ↦ unitaryPropagator ham 0 (t j) * U_F j)) kPlus kMinus := by
  let V : Fin (n + 1) → (H →L[ℂ] H) :=
    Fin.cons U_ρ (fun j ↦ unitaryPropagator ham 0 (t j) * U_F j)
  have hV : ∀ r, V r ∈ unitary (H →L[ℂ] H) := by
    intro r; refine Fin.cases hU_ρ (fun j ↦
      Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hcont hsa 0 (t j)) (hU_F j)) r
  have hev : ∀ (j : Fin n) (x : Ω j),
      evolvedProj ham (P j) (t j) x =
        ∑ k : ι, if eig j k = x then genericProj b (V j.succ) k else 0 := fun j x ↦ by
    rw [evolvedProj_apply, hP j, mapDomain_apply_eq_sum_filter', Finset.mul_sum, Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · change (unitaryPropagator ham 0 (t j)).toLinearMap * genericProj b (U_F j) k *
          (unitaryPropagator ham (t j) 0).toLinearMap = genericProj b (V j.succ) k
      simp only [genericProj_eq, V, Fin.cons_succ]
      rw [star_mul, ← star_unitaryPropagator hcont hsa 0 (t j)]
      simp [mul_assoc]
    · simp
  let cEquiv := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)
  have hterm_eq : ∀ (a : ι) (gPlus gMinus : Fin n → ι),
      ((Real.sqrt (ρ_eig a * ρ_eig a) : ℝ) : ℂ) *
          genericBiProb b V (@Fin.cons n (fun _ ↦ ι) a gPlus)
            (@Fin.cons n (fun _ ↦ ι) a gMinus) =
        (ρ_eig a : ℂ) *
          LinearMap.trace ℂ H
            (leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j)) *
              genericProj b U_ρ a *
              rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j))) := by
    intro a gPlus gMinus
    have hsq : Real.sqrt (ρ_eig a * ρ_eig a) = ρ_eig a := by
      rw [← sq, Real.sqrt_sq (hρ_nonneg a)]
    have hproj_idem : genericProj b U_ρ a * genericProj b U_ρ a = genericProj b U_ρ a :=
      ((isProjectiveMeasurement_genericProj b hU_ρ).isStarProjection a).isIdempotentElem.eq
    rw [hsq, genericBiProb_eq_trace_of_unitary b hV]
    have hL :
        leftOrderedFinProd (fun r ↦ genericProj b (V r) (@Fin.cons n (fun _ ↦ ι) a gPlus r)) =
          leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j)) *
            genericProj b U_ρ a := by
      have hfun :
          (fun r ↦ genericProj b (V r) (@Fin.cons n (fun _ ↦ ι) a gPlus r)) =
            Fin.cons (genericProj b U_ρ a) (fun j ↦ genericProj b (V j.succ) (gPlus j)) := by
        funext r; exact Fin.cases rfl (fun _ ↦ rfl) r
      rw [hfun, leftOrderedFinProd_cons]
    have hR :
        rightOrderedFinProd (fun r ↦ genericProj b (V r) (@Fin.cons n (fun _ ↦ ι) a gMinus r)) =
          genericProj b U_ρ a *
            rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j)) := by
      have hfun :
          (fun r ↦ genericProj b (V r) (@Fin.cons n (fun _ ↦ ι) a gMinus r)) =
            Fin.cons (genericProj b U_ρ a) (fun j ↦ genericProj b (V j.succ) (gMinus j)) := by
        funext r; exact Fin.cases rfl (fun _ ↦ rfl) r
      rw [hfun, rightOrderedFinProd_cons]
    rw [hL, hR, ← mul_assoc, mul_assoc _ (genericProj b U_ρ a) (genericProj b U_ρ a), hproj_idem]
  have hrhs :
      ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
          (∏ j : Fin n,
            (if eig j (kPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
              (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
            ((Real.sqrt (ρ_eig (kPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
            genericBiProb b V kPlus kMinus =
        ∑ a : ι, (ρ_eig a : ℂ) *
          LinearMap.trace ℂ H
            (leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) *
              genericProj b U_ρ a *
              rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j))) := by
    rw [← Fintype.sum_equiv cEquiv
      (fun pPlus ↦ ∑ kMinus : Fin (n + 1) → ι,
        (∏ j : Fin n,
          (if eig j (cEquiv pPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
            (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
          ((Real.sqrt (ρ_eig (cEquiv pPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
          genericBiProb b V (cEquiv pPlus) kMinus)
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs =>
      arg 2; ext gPlus
      rw [← Fintype.sum_equiv cEquiv
        (fun pMinus ↦
          (∏ j : Fin n,
            (if eig j (cEquiv (a, gPlus) j.succ) = fPlus j then (1 : ℂ) else 0) *
              (if eig j (cEquiv pMinus j.succ) = fMinus j then (1 : ℂ) else 0)) *
            ((Real.sqrt (ρ_eig (cEquiv (a, gPlus) 0) * ρ_eig (cEquiv pMinus 0)) : ℝ) : ℂ) *
            genericBiProb b V (cEquiv (a, gPlus)) (cEquiv pMinus))
        _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hcollapse : ∀ c : ι,
        ∑ gPlus : Fin n → ι, ∑ gMinus : Fin n → ι,
            (∏ j : Fin n,
              (if eig j (cEquiv (a, gPlus) j.succ) = fPlus j then (1 : ℂ) else 0) *
                (if eig j (cEquiv (c, gMinus) j.succ) = fMinus j then (1 : ℂ) else 0)) *
              ((Real.sqrt (ρ_eig (cEquiv (a, gPlus) 0) * ρ_eig (cEquiv (c, gMinus) 0)) : ℝ) : ℂ) *
              genericBiProb b V (cEquiv (a, gPlus)) (cEquiv (c, gMinus)) =
          if a = c then
            ∑ gPlus : Fin n → ι, ∑ gMinus : Fin n → ι,
              (∏ j : Fin n,
                (if eig j (gPlus j) = fPlus j then (1 : ℂ) else 0) *
                  (if eig j (gMinus j) = fMinus j then (1 : ℂ) else 0)) *
                ((ρ_eig a : ℂ) *
                  LinearMap.trace ℂ H
                    (leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j)) *
                      genericProj b U_ρ a *
                      rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j))))
          else 0 := fun c ↦ by
      split_ifs with hac
      · subst hac
        refine Finset.sum_congr rfl fun gPlus _ ↦ Finset.sum_congr rfl fun gMinus _ ↦ ?_
        simp only [cEquiv, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        rw [mul_assoc, hterm_eq a gPlus gMinus]
      · refine Finset.sum_eq_zero fun gPlus _ ↦ Finset.sum_eq_zero fun gMinus _ ↦ ?_
        simp [cEquiv, hac]
    simp_rw [hcollapse]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hfactor :
        ∑ gPlus : Fin n → ι, ∑ gMinus : Fin n → ι,
            (∏ j : Fin n,
              (if eig j (gPlus j) = fPlus j then (1 : ℂ) else 0) *
                (if eig j (gMinus j) = fMinus j then (1 : ℂ) else 0)) *
              ((ρ_eig a : ℂ) *
                LinearMap.trace ℂ H
                  (leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j)) *
                    genericProj b U_ρ a *
                    rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j)))) =
          (ρ_eig a : ℂ) *
            LinearMap.trace ℂ H
              ((∑ gPlus : Fin n → ι,
                  (∏ j : Fin n, if eig j (gPlus j) = fPlus j then (1 : ℂ) else 0) •
                    leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j))) *
                genericProj b U_ρ a *
                (∑ gMinus : Fin n → ι,
                  (∏ j : Fin n, if eig j (gMinus j) = fMinus j then (1 : ℂ) else 0) •
                    rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j)))) := by
      rw [Finset.sum_mul, Finset.sum_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun gPlus _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun gMinus _ ↦ ?_
      rw [Finset.prod_mul_distrib, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hL_sum :
        (∑ gPlus : Fin n → ι,
            (∏ j : Fin n, if eig j (gPlus j) = fPlus j then (1 : ℂ) else 0) •
              leftOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gPlus j))) =
          leftOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fPlus j)) := by
      rw [sum_leftOrderedFinProd_ite (fun j k ↦ eig j k = fPlus j)
        (fun j k ↦ genericProj b (V j.succ) k)]
      simp_rw [← hev]
    have hR_sum :
        (∑ gMinus : Fin n → ι,
            (∏ j : Fin n, if eig j (gMinus j) = fMinus j then (1 : ℂ) else 0) •
              rightOrderedFinProd (fun j ↦ genericProj b (V j.succ) (gMinus j))) =
          rightOrderedFinProd (fun j ↦ evolvedProj ham (P j) (t j) (fMinus j)) := by
      rw [sum_rightOrderedFinProd_ite (fun j k ↦ eig j k = fMinus j)
        (fun j k ↦ genericProj b (V j.succ) k)]
      simp_rw [← hev]
    rw [hfactor, hL_sum, hR_sum]
  rw [multiObsQuantumBiProb_apply, hρ_eq, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hrhs.symm
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Multi-observable basis-overlap `ℓ¹` bound: the `ℓ¹` norm of any multi-observable
bi-probability distribution is bounded by the square of the state-weighted sum of moduli of
sequential basis-transition amplitudes. -/
theorem biProbL1Norm_multiObsQuantumBiProb_le_sq {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {U_ρ : H →L[ℂ] H} (hU_ρ : U_ρ ∈ unitary (H →L[ℂ] H))
    {ρ_eig : ι → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ_eig k)
    {ρ : H →ₗ[ℂ] H} (hρ_eq : ρ = ∑ k : ι, (ρ_eig k : ℂ) • genericProj b U_ρ k)
    {U_F : Fin n → (H →L[ℂ] H)} (hU_F : ∀ j, U_F j ∈ unitary (H →L[ℂ] H))
    (eig : Fin n → ι → Ω)
    {P : Fin n → Ω →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ j,
      P j = Finsupp.mapDomain (eig j)
        (Finsupp.equivFunOnFinite.symm fun k ↦ genericProj b (U_F j) k))
    (t : Fin n → ℝ) :
    let t_ext : Fin (n + 1) → ℝ := Fin.cons 0 t
    let U_ext : Fin (n + 1) → (H →L[ℂ] H) := Fin.cons U_ρ U_F
    biProbL1Norm (multiObsQuantumBiProb ham ρ P t) ≤
      (∑ k : Fin (n + 1) → ι,
        Real.sqrt (ρ_eig (k 0)) *
          ∏ j : Fin n,
            ‖⟪b (k j.succ),
              (star (U_ext j.succ) *
                unitaryPropagator ham (t_ext j.succ) (t_ext j.castSucc) *
                U_ext j.castSucc) (b (k j.castSucc))⟫_ℂ‖) ^ 2 := by
  classical
  intro t_ext U_ext
  let V : Fin (n + 1) → (H →L[ℂ] H) :=
    Fin.cons U_ρ (fun j ↦ unitaryPropagator ham 0 (t j) * U_F j)
  have hV : ∀ r, V r ∈ unitary (H →L[ℂ] H) := fun r ↦
    Fin.cases hU_ρ (fun j ↦
      Submonoid.mul_mem _ (unitaryPropagator_mem_unitary hcont hsa 0 (t j)) (hU_F j)) r
  have hV_eq : ∀ r : Fin (n + 1), V r = unitaryPropagator ham 0 (t_ext r) * U_ext r := fun r ↦
    Fin.cases (by simp [V, t_ext, U_ext, unitaryPropagator_self hcont]) (fun _ ↦ rfl) r
  have hstep_op : ∀ j : Fin n,
      star (V j.succ) * V j.castSucc =
        star (U_ext j.succ) *
          unitaryPropagator ham (t_ext j.succ) (t_ext j.castSucc) * U_ext j.castSucc := fun j ↦ by
    rw [hV_eq j.succ, hV_eq j.castSucc, star_mul, star_unitaryPropagator hcont hsa]
    calc
      (star (U_ext j.succ) * unitaryPropagator ham (t_ext j.succ) 0) *
          (unitaryPropagator ham 0 (t_ext j.castSucc) * U_ext j.castSucc)
        = star (U_ext j.succ) *
            (unitaryPropagator ham (t_ext j.succ) 0 *
              unitaryPropagator ham 0 (t_ext j.castSucc)) * U_ext j.castSucc := by simp [mul_assoc]
      _ = star (U_ext j.succ) *
            unitaryPropagator ham (t_ext j.succ) (t_ext j.castSucc) * U_ext j.castSucc := by
          rw [unitaryPropagator_mul hcont]
  let A : (Fin (n + 1) → ι) → ℝ := fun k ↦
    Real.sqrt (ρ_eig (k 0)) *
      ∏ j : Fin n,
        ‖⟪b (k j.succ),
          (star (U_ext j.succ) *
            unitaryPropagator ham (t_ext j.succ) (t_ext j.castSucc) *
            U_ext j.castSucc) (b (k j.castSucc))⟫_ℂ‖
  have hterm_le : ∀ kPlus kMinus : Fin (n + 1) → ι,
      ‖((Real.sqrt (ρ_eig (kPlus 0) * ρ_eig (kMinus 0)) : ℝ) : ℂ) *
          genericBiProb b V kPlus kMinus‖ ≤ A kPlus * A kMinus := by
    intro kPlus kMinus
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_mul (hρ_nonneg (kPlus 0))]
    have hg : ‖genericBiProb b V kPlus kMinus‖ ≤
        (∏ j : Fin n,
            ‖⟪b (kPlus j.succ), (star (V j.succ) * V j.castSucc) (b (kPlus j.castSucc))⟫_ℂ‖) *
          ∏ j : Fin n,
            ‖⟪b (kMinus j.succ), (star (V j.succ) * V j.castSucc) (b (kMinus j.castSucc))⟫_ℂ‖ := by
      rw [genericBiProb_eq_prod b hV, norm_mul, norm_mul, norm_prod]
      simp_rw [norm_mul, norm_star, Finset.prod_mul_distrib]
      have hite :
          ‖if kPlus (Fin.last n) = kMinus (Fin.last n) then (1 : ℂ) else 0‖ *
              ‖if kPlus 0 = kMinus 0 then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
      exact (mul_le_mul_of_nonneg_right hite
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (one_mul _)
    simp_rw [hstep_op] at hg
    exact (mul_le_mul_of_nonneg_left hg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by dsimp only [A]; ring)
  have hpart : ∀ k : Fin (n + 1) → ι,
      ∑ f : Fin n → Ω, ∏ j : Fin n, (if eig j (k j.succ) = f j then (1 : ℝ) else 0) = 1 := by
    intro k
    have hprod_eq : ∀ f : Fin n → Ω,
        (∏ j : Fin n, if eig j (k j.succ) = f j then (1 : ℝ) else 0) =
          if f = (fun j ↦ eig j (k j.succ)) then 1 else 0 := fun f ↦ by
      split_ifs with hf
      · subst hf; simp
      · obtain ⟨j, hj⟩ : ∃ j, f j ≠ eig j (k j.succ) := by
          by_contra hall; push Not at hall; exact hf (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
    simp_rw [hprod_eq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    biProbL1Norm (multiObsQuantumBiProb ham ρ P t)
      ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
          ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
            (∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
              (∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) *
              (A kPlus * A kMinus) := by
        rw [biProbL1Norm_def]
        refine Finset.sum_le_sum fun fPlus _ ↦ Finset.sum_le_sum fun fMinus _ ↦ ?_
        rw [multiObsQuantumBiProb_eq_sum_genericBiProb b hcont hsa hU_ρ hρ_nonneg hρ_eq hU_F
          eig hP t fPlus fMinus]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kPlus _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kMinus _ ↦ ?_)
        rw [mul_assoc, norm_mul, norm_prod]
        have hprod_norm :
            (∏ j : Fin n,
                ‖(if eig j (kPlus j.succ) = fPlus j then (1 : ℂ) else 0) *
                  (if eig j (kMinus j.succ) = fMinus j then (1 : ℂ) else 0)‖) =
              (∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
                (∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [hprod_norm]
        exact mul_le_mul_of_nonneg_left (hterm_le kPlus kMinus)
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    _ = (∑ k : Fin (n + 1) → ι, A k) ^ 2 := by
        have hswap1 :
            ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
                ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
                  (∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
                    (∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) *
                    (A kPlus * A kMinus) =
              ∑ kPlus : Fin (n + 1) → ι, ∑ kMinus : Fin (n + 1) → ι,
                (∑ fPlus : Fin n → Ω,
                    ∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
                  (∑ fMinus : Fin n → Ω,
                    ∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) *
                  (A kPlus * A kMinus) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext fMinus; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kPlus _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext fPlus; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kMinus _ ↦ ?_
          have hinner_pull : ∀ fPlus : Fin n → Ω,
              ∑ fMinus : Fin n → Ω,
                  ((∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
                    ∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) *
                    (A kPlus * A kMinus) =
                ((∏ j : Fin n, if eig j (kPlus j.succ) = fPlus j then (1 : ℝ) else 0) *
                  ∑ fMinus : Fin n → Ω,
                    ∏ j : Fin n, if eig j (kMinus j.succ) = fMinus j then (1 : ℝ) else 0) *
                  (A kPlus * A kMinus) := fun fPlus ↦ by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [hinner_pull, ← Finset.sum_mul]
        rw [hswap1]
        simp_rw [hpart, one_mul, ← Finset.sum_mul_sum, sq]

end GenericBiProb

end Papers.arxiv_2402_01218
