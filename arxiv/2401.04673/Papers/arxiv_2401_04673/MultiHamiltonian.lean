module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.MiuraTheoremSix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Compatible Multi-Hamiltonian Poisson Tensors and Representations

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines
the compatible Poisson tensors $\pi_s$ ($0 \le s \le \alpha$), proves that $\pi_s$ is the
pushforward of $\bar{\pi}_0$ along $\mathfrak{M}_s^{-1}$ and satisfies the Jacobi identity, and
establishes the $(\alpha + 1)$-Hamiltonian representation
$X_i^{(k)} = \pi_s \, d h_{i - s}^{(k)}$ using the extended Hamiltonian family $h_j^{(k)}$.

## Main declarations

- **Compatible Poisson tensors**: `multiHamiltonianPoissonMatrix`,
  `multiHamiltonianPoissonMatrix_transpose`,
  `isSkewSymmetricOperatorField_multiHamiltonianPoissonMatrix`,
  `multiHamiltonianPoissonMatrix_zero`, `multiHamiltonianPoissonMatrix_eq_pushforward`.
- **Differentiability & local inverse of Miura maps**: `differentiableAt_miuraMap`,
  `differentiableAt_miuraInv`, `miuraMap_comp_miuraInv_eventuallyEq`,
  `h_comp_miuraInv_eventuallyEq_hbar`.
- **Jacobi identity via pushforward**: `jacobiator_pushforward_eq_zero`,
  `multiHamiltonianPoissonMatrix_jacobiator_eq_zero`.
- **Jacobian gradient chain rule**: `transpose_coordJacobianMatrix_mulVec_grad`.
- **Multi-Hamiltonian representations**: `multiHamiltonian_representation_casimir`,
  `multiHamiltonian_representation_ham`, `extendedHam`, `extendedHam_of_nonneg`,
  `extendedHam_of_neg`, `extendedHam_of_ge`, `multiHamiltonian_representation_unified`.

## Source correspondence

From `main.tex` (Section 5, lines 1366–1426):
- `\label{5.4}`: `multiHamiltonianPoissonMatrix_zero`.
- `\label{5.11}`, `\label{5.11m}`: `multiHamiltonianPoissonMatrix`,
  `multiHamiltonianPoissonMatrix_transpose`, `multiHamiltonianPoissonMatrix_eq_pushforward`,
  `multiHamiltonianPoissonMatrix_jacobiator_eq_zero`.
- Theorem 7: `multiHamiltonian_representation_casimir`,
  `multiHamiltonian_representation_ham`.
- `\label{bH}`: `extendedHam`, `multiHamiltonian_representation_unified`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

section MultiHamiltonian

variable {n m α : ℕ}

private noncomputable def multiHamiltonianPoissonEntry (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (idx₁ idx₂ : Fin ((n + n) + m * α)) : ℝ :=
  (∑ i : Fin n, extLamCoord i ξ ^ s *
    ((if idx₁ = extLamIdx i ∧ idx₂ = extMuIdx i then 1 else 0) -
     (if idx₁ = extMuIdx i ∧ idx₂ = extLamIdx i then 1 else 0))) +
  ∑ k : Fin m, ∑ j : Fin α, if hj : j.val < s then
    let r : Fin (blockLen k) := ⟨s - 1 - j.val, by have := hα k; omega⟩
    let Xr := noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ
    (if idx₂ = extCasimirIdx k j then Xr idx₁ else 0) -
    (if idx₁ = extCasimirIdx k j then Xr idx₂ else 0)
  else 0

/-- The $s$-th compatible Poisson tensor $\pi_s$ for $s \in \{0, \dots, \alpha\}$ in the
coordinates $(\bm{\lambda}, \bm{\mu}, \bm{c})$, defined by
$\pi_s = \sum_{i=1}^n \lambda_i^s \partial_{\lambda_i} \wedge \partial_{\mu_i} +
\sum_{k=1}^m \sum_{j=1}^s X_j^{(k)} \wedge \partial_{c_{s-j+1}^{(k)}}$. -/
noncomputable def multiHamiltonianPoissonMatrix (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    Matrix (Fin ((n + n) + m * α)) (Fin ((n + n) + m * α)) ℝ :=
  Matrix.of (multiHamiltonianPoissonEntry blockLen hα s hs h ξ)

theorem multiHamiltonianPoissonMatrix_def (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k)
    (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h = fun ξ ↦
      Matrix.of fun idx₁ idx₂ ↦
        (∑ i : Fin n, extLamCoord i ξ ^ s *
          ((if idx₁ = extLamIdx i ∧ idx₂ = extMuIdx i then 1 else 0) -
           (if idx₁ = extMuIdx i ∧ idx₂ = extLamIdx i then 1 else 0))) +
        ∑ k : Fin m, ∑ j : Fin α, if hj : j.val < s then
          let r : Fin (blockLen k) := ⟨s - 1 - j.val, by have := hα k; omega⟩
          let Xr := noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ
          (if idx₂ = extCasimirIdx k j then Xr idx₁ else 0) -
          (if idx₁ = extCasimirIdx k j then Xr idx₂ else 0)
        else 0 := by
  unfold multiHamiltonianPoissonMatrix multiHamiltonianPoissonEntry; rfl

@[grind =] theorem multiHamiltonianPoissonMatrix_apply (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (idx₁ idx₂ : Fin ((n + n) + m * α)) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ idx₁ idx₂ =
      (∑ i : Fin n, extLamCoord i ξ ^ s *
        ((if idx₁ = extLamIdx i ∧ idx₂ = extMuIdx i then 1 else 0) -
         (if idx₁ = extMuIdx i ∧ idx₂ = extLamIdx i then 1 else 0))) +
      ∑ k : Fin m, ∑ j : Fin α, if hj : j.val < s then
        let r : Fin (blockLen k) := ⟨s - 1 - j.val, by have := hα k; omega⟩
        let Xr := noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ
        (if idx₂ = extCasimirIdx k j then Xr idx₁ else 0) -
        (if idx₁ = extCasimirIdx k j then Xr idx₂ else 0)
      else 0 := by
  unfold multiHamiltonianPoissonMatrix multiHamiltonianPoissonEntry; rfl

/-- Skew-symmetry of the compatible Poisson matrix $\pi_s$. -/
theorem multiHamiltonianPoissonMatrix_transpose (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    (multiHamiltonianPoissonMatrix blockLen hα s hs h ξ).transpose =
      -multiHamiltonianPoissonMatrix blockLen hα s hs h ξ := by
  ext idx₁ idx₂
  simp only [Matrix.transpose_apply, Matrix.neg_apply, multiHamiltonianPoissonMatrix_apply,
    neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (idx₂ = extMuIdx (m := m) (α := α) i ∧ idx₁ = extLamIdx i) ↔
      (idx₁ = extLamIdx i ∧ idx₂ = extMuIdx i) := and_comm
    have h2 : (idx₂ = extLamIdx (m := m) (α := α) i ∧ idx₁ = extMuIdx i) ↔
      (idx₁ = extMuIdx i ∧ idx₂ = extLamIdx i) := and_comm
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj <;> ring

/-- Pointwise skew-symmetry of `multiHamiltonianPoissonMatrix` as an operator field. -/
theorem isSkewSymmetricOperatorField_multiHamiltonianPoissonMatrix (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ) :
    IsSkewSymmetricOperatorField (multiHamiltonianPoissonMatrix blockLen hα s hs h) :=
  fun ξ ↦ multiHamiltonianPoissonMatrix_transpose blockLen hα s hs h ξ

@[simp]
theorem multiHamiltonianPoissonMatrix_extLam_extLam (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p q : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extLamIdx p) (extLamIdx q) = 0 := by
  simp [multiHamiltonianPoissonMatrix_apply, extLamIdx_eq_extMuIdx_iff,
    extLamIdx_eq_extCasimirIdx_iff]

@[simp]
theorem multiHamiltonianPoissonMatrix_extMu_extMu (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p q : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extMuIdx p) (extMuIdx q) = 0 := by
  simp [multiHamiltonianPoissonMatrix_apply, extMuIdx_eq_extLamIdx_iff,
    extMuIdx_eq_extCasimirIdx_iff]

@[simp]
theorem multiHamiltonianPoissonMatrix_extLam_extMu (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p q : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extLamIdx p) (extMuIdx q) =
      if p = q then extLamCoord p ξ ^ s else 0 := by
  simp only [multiHamiltonianPoissonMatrix_apply, extLamIdx_eq_extLamIdx_iff,
    extMuIdx_eq_extMuIdx_iff, extLamIdx_eq_extMuIdx_iff, extMuIdx_eq_extLamIdx_iff,
    extMuIdx_eq_extCasimirIdx_iff, extLamIdx_eq_extCasimirIdx_iff, and_false,
    ↓reduceIte, sub_zero]
  rw [Finset.sum_eq_single p]
  · by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  · intro i _ hip; simp [Ne.symm hip]
  · intro hmem; exact (hmem (Finset.mem_univ p)).elim

@[simp]
theorem multiHamiltonianPoissonMatrix_extMu_extLam (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p q : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extMuIdx p) (extLamIdx q) =
      if p = q then -extLamCoord p ξ ^ s else 0 := by
  have ht := congrFun (congrFun
    (multiHamiltonianPoissonMatrix_transpose blockLen hα s hs h ξ) (extLamIdx q)) (extMuIdx p)
  simp only [Matrix.transpose_apply, Matrix.neg_apply,
    multiHamiltonianPoissonMatrix_extLam_extMu] at ht
  by_cases hpq : p = q
  · subst hpq; simp at ht ⊢; linarith
  · simp [hpq, Ne.symm hpq] at ht ⊢; linarith

private lemma multiHamiltonianPoissonMatrix_nonCasimir_extCasimir (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) {idx : Fin ((n + n) + m * α)}
    (hne : ∀ k' j', idx ≠ extCasimirIdx k' j') (k : Fin m) (j : Fin α) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ idx (extCasimirIdx k j) =
      if hj : j.val < s then
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α)
          (h k ⟨s - 1 - j.val, by have := hα k; omega⟩) ξ idx
      else 0 := by
  simp only [multiHamiltonianPoissonMatrix_apply, extCasimirIdx_eq_extMuIdx_iff,
    extCasimirIdx_eq_extLamIdx_iff, and_false, sub_self, mul_zero, Finset.sum_const_zero,
    hne, ↓reduceIte, sub_zero, zero_add]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · by_cases hj : j.val < s <;> simp [hj]
    · intro j' _ hjj; simp [extCasimirIdx_eq_extCasimirIdx_iff, Ne.symm hjj]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  · intro k' _ hkk
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [extCasimirIdx_eq_extCasimirIdx_iff, Ne.symm hkk]
  · intro hmem; exact (hmem (Finset.mem_univ k)).elim

@[simp]
theorem multiHamiltonianPoissonMatrix_extLam_extCasimir (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) (k : Fin m) (j : Fin α) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extLamIdx p) (extCasimirIdx k j) =
      if hj : j.val < s then
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α)
          (h k ⟨s - 1 - j.val, by have := hα k; omega⟩) ξ (extLamIdx p)
      else 0 :=
  multiHamiltonianPoissonMatrix_nonCasimir_extCasimir blockLen hα s hs h ξ
    (fun k' j' ↦ extLamIdx_ne_extCasimirIdx p k' j') k j

@[simp]
theorem multiHamiltonianPoissonMatrix_extMu_extCasimir (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) (k : Fin m) (j : Fin α) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extMuIdx p) (extCasimirIdx k j) =
      if hj : j.val < s then
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α)
          (h k ⟨s - 1 - j.val, by have := hα k; omega⟩) ξ (extMuIdx p)
      else 0 :=
  multiHamiltonianPoissonMatrix_nonCasimir_extCasimir blockLen hα s hs h ξ
    (fun k' j' ↦ extMuIdx_ne_extCasimirIdx p k' j') k j

@[simp]
theorem multiHamiltonianPoissonMatrix_extCasimir_extLam (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (k : Fin m) (j : Fin α) (p : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extCasimirIdx k j) (extLamIdx p) =
      -multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extLamIdx p) (extCasimirIdx k j) := by
  have ht := congrFun (congrFun
    (multiHamiltonianPoissonMatrix_transpose blockLen hα s hs h ξ) (extLamIdx p))
    (extCasimirIdx k j)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at ht; linarith

@[simp]
theorem multiHamiltonianPoissonMatrix_extCasimir_extMu (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (k : Fin m) (j : Fin α) (p : Fin n) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extCasimirIdx k j) (extMuIdx p) =
      -multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extMuIdx p) (extCasimirIdx k j) := by
  have ht := congrFun (congrFun
    (multiHamiltonianPoissonMatrix_transpose blockLen hα s hs h ξ) (extMuIdx p))
    (extCasimirIdx k j)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at ht; linarith

@[simp]
theorem multiHamiltonianPoissonMatrix_extCasimir_extCasimir (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (k l : Fin m) (i j : Fin α) :
    multiHamiltonianPoissonMatrix blockLen hα s hs h ξ (extCasimirIdx k i) (extCasimirIdx l j) =
      0 := by
  simp only [multiHamiltonianPoissonMatrix_apply,
    noncanonicalHamiltonianVec_piZeroMatrix_extCasimir,
    extCasimirIdx_eq_extLamIdx_iff, extCasimirIdx_eq_extMuIdx_iff, and_false, sub_self, mul_zero,
    Finset.sum_const_zero, ite_self, zero_add]
  exact Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
    split_ifs <;> simp

/-- At $s = 0$, the compatible Poisson tensor $\pi_0$ reduces to the canonical degenerate Poisson
tensor `piZeroMatrix`. -/
@[simp]
theorem multiHamiltonianPoissonMatrix_zero (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    multiHamiltonianPoissonMatrix blockLen hα 0 (Nat.zero_le α) h ξ = piZeroMatrix n m α := by
  ext idx₁ idx₂
  rcases extIdx_cases idx₁ with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩ <;>
    rcases extIdx_cases idx₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k', j', rfl⟩ <;>
    simp only [multiHamiltonianPoissonMatrix_extLam_extLam,
      multiHamiltonianPoissonMatrix_extMu_extMu, multiHamiltonianPoissonMatrix_extLam_extMu,
      multiHamiltonianPoissonMatrix_extMu_extLam, multiHamiltonianPoissonMatrix_extLam_extCasimir,
      multiHamiltonianPoissonMatrix_extMu_extCasimir,
      multiHamiltonianPoissonMatrix_extCasimir_extLam,
      multiHamiltonianPoissonMatrix_extCasimir_extMu,
      multiHamiltonianPoissonMatrix_extCasimir_extCasimir,
      piZeroMatrix_extLam_extLam, piZeroMatrix_extMu_extMu, piZeroMatrix_extLam_extMu,
      piZeroMatrix_extMu_extLam, piZeroMatrix_extCasimir_left, piZeroMatrix_extCasimir_right,
      Nat.not_lt_zero, ↓reduceDIte, pow_zero, neg_zero]

private lemma pushforward_piZeroMatrix_apply
    (J : Matrix (Fin ((n + n) + m * α)) (Fin ((n + n) + m * α)) ℝ)
    (idx₁ idx₂ : Fin ((n + n) + m * α)) :
    ((J * piZeroMatrix n m α) * J.transpose) idx₁ idx₂ =
      ∑ r : Fin n, (J idx₁ (extLamIdx r) * J idx₂ (extMuIdx r) -
        J idx₁ (extMuIdx r) * J idx₂ (extLamIdx r)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hrow : ∀ a, (∑ b, J idx₁ b * piZeroMatrix n m α b a) =
      (∑ r : Fin n, J idx₁ (extLamIdx r) * piZeroMatrix n m α (extLamIdx r) a) +
      ∑ r : Fin n, J idx₁ (extMuIdx r) * piZeroMatrix n m α (extMuIdx r) a := fun a ↦
    sum_extIdx_of_casimir_zero _ fun k j ↦ by rw [piZeroMatrix_extCasimir_left, mul_zero]
  simp_rw [hrow, add_mul, Finset.sum_mul, Finset.sum_add_distrib, sub_eq_add_neg]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (extMuIdx r)]
    · rw [piZeroMatrix_extLam_extMu, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
    · intro a _ ha; rcases extIdx_cases a with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
      · rw [piZeroMatrix_extLam_extLam]; ring
      · rw [piZeroMatrix_extLam_extMu,
          ite_eq_right_iff.mpr fun (h : r = q) ↦ (ha (congrArg extMuIdx h.symm)).elim]
        ring
      · rw [piZeroMatrix_extCasimir_right]; ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (extLamIdx r)]
    · rw [piZeroMatrix_extMu_extLam, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
    · intro a _ ha; rcases extIdx_cases a with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
      · rw [piZeroMatrix_extMu_extLam,
          ite_eq_right_iff.mpr fun (h : r = q) ↦ (ha (congrArg extLamIdx h.symm)).elim]
        ring
      · rw [piZeroMatrix_extMu_extMu]; ring
      · rw [piZeroMatrix_extCasimir_right]; ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Pushforward of $\bar{\pi}_0$ along $\mathfrak{M}_s^{-1}$ produces $\pi_s$. -/
theorem multiHamiltonianPoissonMatrix_eq_pushforward (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    have J := coordJacobianMatrix (miuraInv blockLen hα s hs hbar)
      (miuraMap blockLen hα s hs h ξ)
    (J * piZeroMatrix n m α) * J.transpose =
      multiHamiltonianPoissonMatrix blockLen hα s hs h ξ := by
  intro J
  have hpush := miura_preserves_hamiltonianVec blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hφ₀ hφ hh hhbar hcurve hbar_curve
  have hJ_lam_lam : ∀ p r : Fin n, J (extLamIdx p) (extLamIdx r) = if r = p then 1 else 0 := by
    intro p r; dsimp only [J]
    rw [coordJacobianMatrix_apply,
      show (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extLamIdx p)) = extLamCoord p from
        funext fun yBar ↦ by
          rw [← extLamCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
            extLamCoord_miuraInv],
      extLamCoord_def]
    by_cases hrp : r = p
    · subst hrp; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact partialDeriv_coord_self _ _
    · rw [ite_eq_right_iff.mpr fun h ↦ (hrp h).elim]
      exact partialDeriv_coord_of_ne (extLamIdx_injective.ne hrp) _
  have hJ_lam_mu : ∀ p r : Fin n, J (extLamIdx p) (extMuIdx r) = 0 := by
    intro p r; dsimp only [J]
    rw [coordJacobianMatrix_apply,
      show (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extLamIdx p)) = extLamCoord p from
        funext fun yBar ↦ by
          rw [← extLamCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
            extLamCoord_miuraInv],
      extLamCoord_def]
    exact partialDeriv_coord_of_ne (extLamIdx_ne_extMuIdx p r).symm _
  have hJ_mu : ∀ p r : Fin n,
      J (extMuIdx p) (extLamIdx r) =
        (if r = p then (s : ℝ) * extLamCoord p ξ ^ (s - 1) *
          ((extLamCoord p ξ ^ s)⁻¹ * extMuCoord p ξ) else 0) ∧
      J (extMuIdx p) (extMuIdx r) = if r = p then extLamCoord p ξ ^ s else 0 := by
    intro p r; dsimp only [J]
    have hr : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extMuIdx p)) =
        fun yBar ↦ extLamCoord p yBar ^ s * extMuCoord p yBar :=
      funext fun yBar ↦ by
        rw [← extMuCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
          extMuCoord_miuraInv]
    constructor
    · rw [coordJacobianMatrix_apply, hr,
        partialDeriv_mul _ (f := fun yBar ↦ extLamCoord p yBar ^ s) (g := extMuCoord p)
          ((differentiableAt_extLamCoord p _).pow s) (differentiableAt_extMuCoord p _),
        partialDeriv_pow_coord s (differentiableAt_extLamCoord p _),
        extLamCoord_miuraMap, extMuCoord_miuraMap,
        partialDeriv_extLam_extLam, partialDeriv_extLam_extMu]
      by_cases hrp : r = p
      · simp only [hrp, ↓reduceIte, mul_one, mul_zero, add_zero]
      · simp only [hrp, ↓reduceIte, mul_zero, zero_mul, add_zero]
    · rw [coordJacobianMatrix_apply, hr,
        partialDeriv_mul _ (f := fun yBar ↦ extLamCoord p yBar ^ s) (g := extMuCoord p)
          ((differentiableAt_extLamCoord p _).pow s) (differentiableAt_extMuCoord p _),
        partialDeriv_pow_coord s (differentiableAt_extLamCoord p _),
        extLamCoord_miuraMap, extMuCoord_miuraMap,
        partialDeriv_extMu_extLam, partialDeriv_extMu_extMu]
      by_cases hrp : r = p
      · simp only [hrp, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_add]
      · simp only [hrp, ↓reduceIte, mul_zero, zero_mul, add_zero]
  have hJ_cas_lt : ∀ (k : Fin m) (j : Fin α) (hj : j.val < s) (idx : Fin ((n + n) + m * α)),
      J (extCasimirIdx k j) idx =
        partialDeriv idx (hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩)
          (miuraMap blockLen hα s hs h ξ) := by
    intro k j hj idx; dsimp only [J]; rw [coordJacobianMatrix_apply]; congr 1; funext yBar
    rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
      extCasimirCoord_miuraInv]
    simp only [hj, ↓reduceIte]
  have hJ_cas_ge : ∀ (k : Fin m) (j : Fin α) (hj : ¬ j.val < s) (r : Fin n),
      J (extCasimirIdx k j) (extLamIdx r) = 0 ∧ J (extCasimirIdx k j) (extMuIdx r) = 0 := by
    intro k j hj r; dsimp only [J]
    have hr : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx k j)) =
        extCasimirCoord k j := funext fun yBar ↦ by
      rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
        extCasimirCoord_miuraInv]
      simp only [hj, ↓reduceIte]
    rw [coordJacobianMatrix_apply, coordJacobianMatrix_apply, hr, extCasimirCoord_def]
    exact ⟨partialDeriv_coord_of_ne (extLamIdx_ne_extCasimirIdx r k j) _,
      partialDeriv_coord_of_ne (extMuIdx_ne_extCasimirIdx r k j) _⟩
  have hskew : ((J * piZeroMatrix n m α) * J.transpose).transpose =
      -((J * piZeroMatrix n m α) * J.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      piZeroMatrix_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  ext idx₁ idx₂
  rw [pushforward_piZeroMatrix_apply]
  rcases extIdx_cases idx₁ with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, i, rfl⟩ <;>
    rcases extIdx_cases idx₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨l, j, rfl⟩
  · rw [multiHamiltonianPoissonMatrix_extLam_extLam]; simp [hJ_lam_lam, hJ_lam_mu]
  · simp only [hJ_lam_lam, hJ_lam_mu, fun r ↦ (hJ_mu q r).1, fun r ↦ (hJ_mu q r).2,
      multiHamiltonianPoissonMatrix_extLam_extMu]
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q <;> simp [hpq]
    · intro r _ hrp; simp [hrp]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  · simp only [hJ_lam_lam, hJ_lam_mu, zero_mul, sub_zero,
      multiHamiltonianPoissonMatrix_extLam_extCasimir]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]
      by_cases hj : j.val < s
      · simp only [hj, ↓reduceDIte]
        rw [hJ_cas_lt l j hj, ← congrFun (hpush l ⟨s - 1 - j.val, by have := hα l; omega⟩)
          (extLamIdx p), coordJacobianMatrix_miuraInv_mulVec_extLam,
          noncanonicalHamiltonianVec_piZeroMatrix_extLam]
      · simp only [hj, ↓reduceDIte, (hJ_cas_ge l j hj p).2]
    · intro r _ hrp; simp [hrp]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  · simp only [hJ_lam_lam, hJ_lam_mu, fun r ↦ (hJ_mu p r).1, fun r ↦ (hJ_mu p r).2,
      mul_zero, zero_sub, multiHamiltonianPoissonMatrix_extMu_extLam]
    rw [Finset.sum_eq_single q]
    · by_cases hpq : p = q <;> simp [hpq, eq_comm]
    · intro r _ hrq; simp [hrq]
    · intro hm; exact (hm (Finset.mem_univ q)).elim
  · simp only [fun r ↦ (hJ_mu p r).1, fun r ↦ (hJ_mu p r).2, fun r ↦ (hJ_mu q r).1,
      fun r ↦ (hJ_mu q r).2, multiHamiltonianPoissonMatrix_extMu_extMu]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrp : r = p <;> by_cases hrq : r = q
    · subst hrp hrq; ring
    · subst hrp; simp [hrq]
    · subst hrq; simp [hrp]
    · simp [hrp, hrq]
  · simp only [fun r ↦ (hJ_mu p r).1, fun r ↦ (hJ_mu p r).2,
      multiHamiltonianPoissonMatrix_extMu_extCasimir]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
      by_cases hj : j.val < s
      · simp only [hj, ↓reduceDIte]
        rw [hJ_cas_lt l j hj, hJ_cas_lt l j hj,
          ← congrFun (hpush l ⟨s - 1 - j.val, by have := hα l; omega⟩) (extMuIdx p),
          coordJacobianMatrix_miuraInv_mulVec_extMu,
          noncanonicalHamiltonianVec_piZeroMatrix_extLam,
          noncanonicalHamiltonianVec_piZeroMatrix_extMu,
          extLamCoord_miuraMap, extMuCoord_miuraMap]; ring
      · simp only [hj, ↓reduceDIte, (hJ_cas_ge l j hj p).1, (hJ_cas_ge l j hj p).2]; ring
    · intro r _ hrp; simp [hrp]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  · rw [← pushforward_piZeroMatrix_apply,
      show ((J * piZeroMatrix n m α) * J.transpose) (extCasimirIdx k i) (extLamIdx q) =
        ((J * piZeroMatrix n m α) * J.transpose).transpose (extLamIdx q) (extCasimirIdx k i) from
          rfl,
      hskew, Matrix.neg_apply, pushforward_piZeroMatrix_apply,
      multiHamiltonianPoissonMatrix_extCasimir_extLam,
      multiHamiltonianPoissonMatrix_extLam_extCasimir]
    simp only [hJ_lam_lam, hJ_lam_mu, zero_mul, sub_zero]; congr 1
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, one_mul]
      by_cases hi : i.val < s
      · simp only [hi, ↓reduceDIte]
        rw [hJ_cas_lt k i hi, ← congrFun (hpush k ⟨s - 1 - i.val, by have := hα k; omega⟩)
          (extLamIdx q), coordJacobianMatrix_miuraInv_mulVec_extLam,
          noncanonicalHamiltonianVec_piZeroMatrix_extLam]
      · simp only [hi, ↓reduceDIte, (hJ_cas_ge k i hi q).2]
    · intro r _ hrq; simp [hrq]
    · intro hm; exact (hm (Finset.mem_univ q)).elim
  · rw [← pushforward_piZeroMatrix_apply,
      show ((J * piZeroMatrix n m α) * J.transpose) (extCasimirIdx k i) (extMuIdx q) =
        ((J * piZeroMatrix n m α) * J.transpose).transpose (extMuIdx q) (extCasimirIdx k i) from
          rfl,
      hskew, Matrix.neg_apply, pushforward_piZeroMatrix_apply,
      multiHamiltonianPoissonMatrix_extCasimir_extMu,
      multiHamiltonianPoissonMatrix_extMu_extCasimir]
    simp only [fun r ↦ (hJ_mu q r).1, fun r ↦ (hJ_mu q r).2]; congr 1
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte]
      by_cases hi : i.val < s
      · simp only [hi, ↓reduceDIte]
        rw [hJ_cas_lt k i hi, hJ_cas_lt k i hi,
          ← congrFun (hpush k ⟨s - 1 - i.val, by have := hα k; omega⟩) (extMuIdx q),
          coordJacobianMatrix_miuraInv_mulVec_extMu,
          noncanonicalHamiltonianVec_piZeroMatrix_extLam,
          noncanonicalHamiltonianVec_piZeroMatrix_extMu,
          extLamCoord_miuraMap, extMuCoord_miuraMap]; ring
      · simp only [hi, ↓reduceDIte, (hJ_cas_ge k i hi q).1, (hJ_cas_ge k i hi q).2]; ring
    · intro r _ hrq; simp [hrq]
    · intro hm; exact (hm (Finset.mem_univ q)).elim
  · simp only [multiHamiltonianPoissonMatrix_extCasimir_extCasimir]
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp_rw [hJ_cas_lt k i hi, hJ_cas_lt l j hj]
      have hbr := shiftedBlock_involution blockLen hsum hα s hs φ₀ φ h hbar hlam hdet hφ₀ hφ
        hhbar hbar_curve k l ⟨s - 1 - i.val, by have := hα k; omega⟩
        ⟨s - 1 - j.val, by have := hα l; omega⟩
      rwa [noncanonicalBracket_piZeroMatrix_apply] at hbr
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [(hJ_cas_ge l j hj r).1, (hJ_cas_ge l j hj r).2]; ring
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [(hJ_cas_ge k i hi r).1, (hJ_cas_ge k i hi r).2]; ring
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [(hJ_cas_ge k i hi r).1, (hJ_cas_ge k i hi r).2]; ring

/-- Differentiability of the finite-dimensional Miura map $\mathfrak{M}_s$ at $\xi$. -/
theorem differentiableAt_miuraMap (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ) :
    DifferentiableAt ℝ (miuraMap blockLen hα s hs h) ξ := by
  rw [differentiableAt_pi]
  intro idx
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩
  · have hfn : (fun y ↦ miuraMap blockLen hα s hs h y (extLamIdx p)) = extLamCoord p :=
      funext fun y ↦ by
        rw [← extLamCoord_apply (m := m) (α := α) p (miuraMap blockLen hα s hs h y),
          extLamCoord_miuraMap]
    rw [hfn]; exact differentiableAt_extLamCoord p ξ
  · have hfn : (fun y ↦ miuraMap blockLen hα s hs h y (extMuIdx p)) =
        fun y ↦ (extLamCoord p y ^ s)⁻¹ * extMuCoord p y :=
      funext fun y ↦ by
        rw [← extMuCoord_apply (m := m) (α := α) p (miuraMap blockLen hα s hs h y),
          extMuCoord_miuraMap]
    rw [hfn]
    exact (((differentiableAt_extLamCoord p ξ).pow s).inv
      (pow_ne_zero s (hlam p))).fun_mul (differentiableAt_extMuCoord p ξ)
  · by_cases hj : j.val < s
    · have hfn : (fun y ↦ miuraMap blockLen hα s hs h y (extCasimirIdx k j)) =
          h k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩ :=
        funext fun y ↦ by
          rw [← extCasimirCoord_apply (n := n) k j (miuraMap blockLen hα s hs h y),
            extCasimirCoord_miuraMap]
          simp only [hj, ↓reduceIte]
      rw [hfn]; exact hh k ⟨blockLen k - 1 - j.val, by have := hα k; omega⟩
    · have hfn : (fun y ↦ miuraMap blockLen hα s hs h y (extCasimirIdx k j)) =
          extCasimirCoord k j :=
        funext fun y ↦ by
          rw [← extCasimirCoord_apply (n := n) k j (miuraMap blockLen hα s hs h y),
            extCasimirCoord_miuraMap]
          simp only [hj, ↓reduceIte]
      rw [hfn]; exact differentiableAt_extCasimirCoord k j ξ

/-- Differentiability of the inverse Miura map $\mathfrak{M}_s^{-1}$ at $\bar{\xi}$. -/
theorem differentiableAt_miuraInv (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar) :
    DifferentiableAt ℝ (miuraInv blockLen hα s hs hbar) ξBar := by
  rw [differentiableAt_pi]
  intro idx
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩
  · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extLamIdx p)) = extLamCoord p :=
      funext fun yBar ↦ by
        rw [← extLamCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
          extLamCoord_miuraInv]
    rw [hfn]; exact differentiableAt_extLamCoord p ξBar
  · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extMuIdx p)) =
        fun yBar ↦ extLamCoord p yBar ^ s * extMuCoord p yBar :=
      funext fun yBar ↦ by
        rw [← extMuCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
          extMuCoord_miuraInv]
    rw [hfn]
    exact ((differentiableAt_extLamCoord p ξBar).pow s).fun_mul
      (differentiableAt_extMuCoord p ξBar)
  · by_cases hj : j.val < s
    · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx k j)) =
          hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ :=
        funext fun yBar ↦ by
          rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
            extCasimirCoord_miuraInv]
          simp only [hj, ↓reduceIte]
      rw [hfn]; exact hhbar k ⟨s - 1 - j.val, by have := hα k; omega⟩
    · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx k j)) =
          extCasimirCoord k j :=
        funext fun yBar ↦ by
          rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
            extCasimirCoord_miuraInv]
          simp only [hj, ↓reduceIte]
      rw [hfn]; exact differentiableAt_extCasimirCoord k j ξBar

private lemma eventually_isUnit_det_blockSepMatrix (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (φ : Fin m → ℝ → ℝ → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ]) :
    ∀ᶠ y in 𝓝 ξ, IsUnit (blockSepMatrix blockLen hsum φ y).det := by
  have hmat_cont : ContinuousAt (fun y ↦ blockSepMatrix blockLen hsum φ y) ξ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun idx ↦ ?_
    set kr := (blockIdxEquiv blockLen hsum).symm idx
    have hpair : DifferentiableAt ℝ
        (fun y ↦ (![extLamCoord i y, extMuCoord i y] : Fin 2 → ℝ)) ξ :=
      differentiableAt_pi.mpr fun ⟨j, hj⟩ ↦ by
        rcases j with _ | _ | _
        · exact differentiableAt_extLamCoord i ξ
        · exact differentiableAt_extMuCoord i ξ
        · omega
    have hφ_y : ContinuousAt (fun y ↦ φ kr.1 (extLamCoord i y) (extMuCoord i y)) ξ :=
      (DifferentiableAt.comp (g := fun uv : Fin 2 → ℝ ↦ φ kr.1 (uv 0) (uv 1))
        ξ (hφ kr.1 i) hpair).continuousAt
    have hpow_y : ContinuousAt
        (fun y ↦ extLamCoord i y ^ (blockLen kr.1 - 1 - kr.2.val)) ξ :=
      ((differentiableAt_extLamCoord i ξ).pow _).continuousAt
    have hmul_y : ContinuousAt
        (fun y ↦ φ kr.1 (extLamCoord i y) (extMuCoord i y) *
          extLamCoord i y ^ (blockLen kr.1 - 1 - kr.2.val)) ξ :=
      hφ_y.mul hpow_y
    simpa only [blockSepMatrix_apply] using hmul_y
  have hdet_cont : ContinuousAt (fun y ↦ (blockSepMatrix blockLen hsum φ y).det) ξ :=
    (continuous_id.matrix_det).continuousAt.comp hmat_cont
  exact Filter.Eventually.mono
    (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet.ne_zero))
    fun _ hne ↦ isUnit_iff_ne_zero.mpr hne

private lemma eventually_miuraInv_right_setup (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      (∀ p : Fin n, extLamCoord p yBar ≠ 0) ∧
      IsUnit (blockSepMatrix blockLen hsum φ (miuraInv blockLen hα s hs hbar yBar)).det ∧
      (∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) ∧
      (∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
        (extLamCoord i (miuraInv blockLen hα s hs hbar yBar))
        (extMuCoord i (miuraInv blockLen hα s hs hbar yBar))
        (fun k r ↦ h k r (miuraInv blockLen hα s hs hbar yBar))
        (fun k j ↦ extCasimirCoord k j (miuraInv blockLen hα s hs hbar yBar)) = 0) := by
  have hleft_pt := miuraInv_left_inv blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hdiff_inv := differentiableAt_miuraInv blockLen hα s hs hbar hhbar
  have htend : Filter.Tendsto (miuraInv blockLen hα s hs hbar)
      (𝓝 (miuraMap blockLen hα s hs h ξ)) (𝓝 ξ) := by
    simpa only [hleft_pt] using hdiff_inv.continuousAt.tendsto
  have hlam_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      ∀ p : Fin n, extLamCoord p yBar ≠ 0 :=
    Filter.eventually_all.mpr fun p ↦
      (differentiableAt_extLamCoord p _).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rw [extLamCoord_miuraMap]; exact hlam p))
  have hdet_ev := htend.eventually (eventually_isUnit_det_blockSepMatrix blockLen hsum φ hdet hφ)
  have hcurve_ev := htend.eventually hcurve
  filter_upwards [hlam_ev, hdet_ev, hbar_curve, hcurve_ev] with yBar hy_lam hy_det hy_hbar hy_h
  exact ⟨hy_lam, hy_det, hy_hbar, hy_h⟩

/-- Local right-inverse identity around $\mathfrak{M}_s(\xi)$:
$(\mathfrak{M}_s \circ \mathfrak{M}_s^{-1}) = \mathrm{id}$ on a neighborhood of
$\mathfrak{M}_s(\xi)$. -/
theorem miuraMap_comp_miuraInv_eventuallyEq (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    (miuraMap blockLen hα s hs h ∘ miuraInv blockLen hα s hs hbar) =ᶠ[𝓝
      (miuraMap blockLen hα s hs h ξ)] id := by
  filter_upwards [eventually_miuraInv_right_setup blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ hhbar hcurve hbar_curve] with yBar ⟨hy_lam, hy_det, hy_hbar, hy_h⟩
  exact miuraInv_right_inv blockLen hsum hα s hs φ₀ φ h hbar hy_lam hy_det hy_hbar hy_h

/-- Local Hamiltonian pullback identity around $\mathfrak{M}_s(\xi)$: for $s \le i < n_k$,
$(h_{i - s}^{(k)} \circ \mathfrak{M}_s^{-1}) = \bar{h}_i^{(k)}$ on a neighborhood of
$\mathfrak{M}_s(\xi)$. -/
theorem h_comp_miuraInv_eventuallyEq_hbar (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) (i : Fin (blockLen k)) (hi : s ≤ i.val) :
    (h k ⟨i.val - s, by omega⟩ ∘ miuraInv blockLen hα s hs hbar) =ᶠ[𝓝
      (miuraMap blockLen hα s hs h ξ)] hbar k i := by
  filter_upwards [eventually_miuraInv_right_setup blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ hhbar hcurve hbar_curve] with yBar ⟨hy_lam, hy_det, hy_hbar, hy_h⟩
  have hinv_eq := h_comp_miuraInv_eq_miuraParamInverse blockLen hsum hα s hs φ₀ φ h hbar
    hy_lam hy_det hy_hbar hy_h
  have hk := congrFun (congrFun hinv_eq k) ⟨i.val - s, by omega⟩
  rw [miuraParamInverse_fst] at hk
  dsimp only [Function.comp_apply] at hk ⊢
  have hlt : i.val - s < blockLen k - s := by have := i.isLt; omega
  simp only [hlt, ↓reduceDIte] at hk
  rw [hk]
  congr 1; apply Fin.ext; dsimp; omega

/-- Chain rule for the transpose Jacobian matrix acting on the gradient of a scalar function:
$(D\varphi(x))^\top \nabla g(\varphi(x)) = \nabla(g \circ \varphi)(x)$. -/
theorem transpose_coordJacobianMatrix_mulVec_grad {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} {φ : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    (coordJacobianMatrix φ x).transpose.mulVec (grad g (φ x)) = grad (g ∘ φ) x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coordJacobianMatrix_apply,
    grad_apply, partialDeriv_comp_vec hg hφ]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- First branch of the multi-Hamiltonian representation: for $i < s$ (indices $1 \le i \le s$),
$X_i^{(k)}(\xi) = \pi_s(\xi) \, d c_{s - i + 1}^{(k)}(\xi)$. -/
theorem multiHamiltonian_representation_casimir (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) (i : Fin (blockLen k)) (hi : i.val < s) :
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα s hs h)
      (extCasimirCoord k ⟨s - 1 - i.val, by omega⟩) ξ =
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k i) ξ := by
  have hpi := multiHamiltonianPoissonMatrix_eq_pushforward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ₀ hφ hh hhbar hcurve hbar_curve
  have hpush := miura_preserves_hamiltonianVec blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hφ₀ hφ hh hhbar hcurve hbar_curve k i
  have hdiff_inv := differentiableAt_miuraInv blockLen hα s hs hbar hhbar
  have hleft_pt := miuraInv_left_inv blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hcomp : extCasimirCoord k ⟨s - 1 - i.val, by omega⟩ ∘
      miuraInv blockLen hα s hs hbar = hbar k i := by
    funext yBar; rw [Function.comp_apply, extCasimirCoord_miuraInv]
    split_ifs with hcond
    · congr 1; apply Fin.ext; dsimp; omega
    · dsimp at hcond; omega
  rw [noncanonicalHamiltonianVec_def] at hpush ⊢
  rw [← hpi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [← hleft_pt]
  rw [transpose_coordJacobianMatrix_mulVec_grad
    (differentiableAt_extCasimirCoord k ⟨s - 1 - i.val, by omega⟩ _) hdiff_inv, hcomp]
  exact hpush

/-- Second branch of the multi-Hamiltonian representation: for $s \le i < n_k$ (indices
$s + 1 \le i \le n_k$), $X_i^{(k)}(\xi) = \pi_s(\xi) \, d h_{i - s}^{(k)}(\xi)$. -/
theorem multiHamiltonian_representation_ham (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) (i : Fin (blockLen k)) (hi : s ≤ i.val) :
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα s hs h)
      (h k ⟨i.val - s, by omega⟩) ξ =
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k i) ξ := by
  have hpi := multiHamiltonianPoissonMatrix_eq_pushforward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ₀ hφ hh hhbar hcurve hbar_curve
  have hpush := miura_preserves_hamiltonianVec blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hφ₀ hφ hh hhbar hcurve hbar_curve k i
  have hdiff_inv := differentiableAt_miuraInv blockLen hα s hs hbar hhbar
  have hleft_pt := miuraInv_left_inv blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hdiff_h : DifferentiableAt ℝ (h k ⟨i.val - s, by omega⟩)
      (miuraInv blockLen hα s hs hbar (miuraMap blockLen hα s hs h ξ)) := by
    rw [hleft_pt]; exact hh k ⟨i.val - s, by omega⟩
  have hcomp := h_comp_miuraInv_eventuallyEq_hbar blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ hhbar hcurve hbar_curve k i hi
  have hgrad : grad (h k ⟨i.val - s, by omega⟩ ∘ miuraInv blockLen hα s hs hbar)
      (miuraMap blockLen hα s hs h ξ) = grad (hbar k i) (miuraMap blockLen hα s hs h ξ) := by
    ext idx; exact partialDeriv_congr_eventuallyEq idx hcomp
  rw [noncanonicalHamiltonianVec_def] at hpush ⊢
  rw [← hpi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [← hleft_pt]
  rw [transpose_coordJacobianMatrix_mulVec_grad hdiff_h hdiff_inv, hgrad]
  exact hpush

/-- Unified family $h_j^{(k)}$ for $j \in \mathbb{Z}$, extending $h_0^{(k)}, \dots,
h_{n_k - 1}^{(k)}$ by $h_{-1-i}^{(k)} \equiv c_{i+1}^{(k)}$ for $0 \le i < \alpha$ and $0$
outside $[-\alpha, n_k - 1]$. -/
def extendedHam (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) (j : ℤ) (ξ : Fin ((n + n) + m * α) → ℝ) : ℝ :=
  if hj0 : 0 ≤ j ∧ j < (blockLen k : ℤ) then
    h k ⟨j.toNat, by omega⟩ ξ
  else if hjc : -(α : ℤ) ≤ j ∧ j < 0 then
    extCasimirCoord k ⟨(-j - 1).toNat, by omega⟩ ξ
  else 0

theorem extendedHam_def (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) (j : ℤ) :
    extendedHam blockLen h k j = fun ξ ↦
      if hj0 : 0 ≤ j ∧ j < (blockLen k : ℤ) then
        h k ⟨j.toNat, by omega⟩ ξ
      else if hjc : -(α : ℤ) ≤ j ∧ j < 0 then
        extCasimirCoord k ⟨(-j - 1).toNat, by omega⟩ ξ
      else 0 := by
  unfold extendedHam; rfl

@[simp, grind =] theorem extendedHam_apply (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) (j : ℤ) (ξ : Fin ((n + n) + m * α) → ℝ) :
    extendedHam blockLen h k j ξ =
      if hj0 : 0 ≤ j ∧ j < (blockLen k : ℤ) then
        h k ⟨j.toNat, by omega⟩ ξ
      else if hjc : -(α : ℤ) ≤ j ∧ j < 0 then
        extCasimirCoord k ⟨(-j - 1).toNat, by omega⟩ ξ
      else 0 := by
  unfold extendedHam; rfl

theorem extendedHam_of_nonneg (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) {j : ℤ} (hj0 : 0 ≤ j) (hj1 : j < (blockLen k : ℤ)) :
    extendedHam blockLen h k j = h k ⟨j.toNat, by omega⟩ := by
  funext ξ
  simp only [extendedHam_apply, hj0, hj1, and_self, ↓reduceDIte]

theorem extendedHam_of_neg (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) {j : ℤ} (hjc0 : -(α : ℤ) ≤ j) (hjc1 : j < 0) :
    extendedHam blockLen h k j = extCasimirCoord k ⟨(-j - 1).toNat, by omega⟩ := by
  funext ξ
  have hnot : ¬ (0 ≤ j ∧ j < (blockLen k : ℤ)) := by omega
  simp only [extendedHam_apply, hnot, ↓reduceDIte, hjc0, hjc1, and_self]

theorem extendedHam_of_ge (blockLen : Fin m → ℕ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (k : Fin m) {j : ℤ} (hj : (blockLen k : ℤ) ≤ j) :
    extendedHam blockLen h k j = 0 := by
  funext ξ
  have h1 : ¬ (0 ≤ j ∧ j < (blockLen k : ℤ)) := by omega
  have h2 : ¬ (-(α : ℤ) ≤ j ∧ j < 0) := by omega
  simp only [extendedHam_apply, h1, h2, ↓reduceDIte]; rfl

/-- Compact multi-Hamiltonian representation: for every $s \in \{0, \dots, \alpha\}$,
$k \in \{1, \dots, m\}$, and $i \in \{0, \dots, n_k - 1\}$,
$X_i^{(k)}(\xi) = \pi_s(\xi) \, d h_{i - s}^{(k)}(\xi)$. -/
theorem multiHamiltonian_representation_unified (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) (i : Fin (blockLen k)) :
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα s hs h)
      (extendedHam blockLen h k ((i.val : ℤ) - (s : ℤ))) ξ =
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k i) ξ := by
  by_cases hi : i.val < s
  · have heq : extendedHam blockLen h k ((i.val : ℤ) - (s : ℤ)) =
        extCasimirCoord k ⟨s - 1 - i.val, by omega⟩ := by
      rw [extendedHam_of_neg blockLen h k (by omega) (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact multiHamiltonian_representation_casimir blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
      hφ₀ hφ hh hhbar hcurve hbar_curve k i hi
  · have hge : s ≤ i.val := by omega
    have heq : extendedHam blockLen h k ((i.val : ℤ) - (s : ℤ)) =
        h k ⟨i.val - s, by omega⟩ := by
      rw [extendedHam_of_nonneg blockLen h k (by omega) (by have := i.isLt; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact multiHamiltonian_representation_ham blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
      hφ₀ hφ hh hhbar hcurve hbar_curve k i hge

private lemma partialDeriv_noncanonicalBracket_const_at {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {g h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (k : Fin d) :
    partialDeriv k (noncanonicalBracket (fun _ ↦ A) g h) x =
      ∑ i, ∑ j, A i j * (partialDeriv k (partialDeriv i g) x * partialDeriv j h x +
        partialDeriv i g x * partialDeriv k (partialDeriv j h) x) := by
  have hfn : noncanonicalBracket (fun _ ↦ A) g h =
      fun y ↦ ∑ i, ∑ j, A i j * (partialDeriv i g y * partialDeriv j h y) := funext fun y ↦ by
    simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm : ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ A i j * (partialDeriv i g y * partialDeriv j h y)) x :=
    fun i j ↦ DifferentiableAt.const_mul
      ((differentiableAt_partialDeriv hg i).fun_mul (differentiableAt_partialDeriv hh j)) (A i j)
  rw [hfn, partialDeriv_finset_sum Finset.univ k fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_finset_sum Finset.univ k fun j _ ↦ hterm i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [partialDeriv_const_mul,
      partialDeriv_mul k (differentiableAt_partialDeriv hg i) (differentiableAt_partialDeriv hh j)]

private lemma const_jacobi_pair_cancel_at {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) {u v w : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m u x *
        partialDeriv k (partialDeriv i v) x * partialDeriv j w x) +
      (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m w x *
        partialDeriv i u x * partialDeriv k (partialDeriv j v) x) = 0 := by
  have hanti : ∀ a b : Fin d, A b a = -A a b := fun a b ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA a) b
  have hrot : ∀ f : Fin d → Fin d → Fin d → Fin d → ℝ,
      (∑ m, ∑ k, ∑ i, ∑ j, f m k i j) = ∑ i, ∑ j, ∑ k, ∑ m, f m k i j := fun f ↦ by
    calc _ = ∑ m, ∑ i, ∑ k, ∑ j, f m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ k, ∑ j, f m k i j := Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ j, ∑ k, f m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m, ∑ k, f m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ m, f m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrot (fun m k i j ↦ A m k * A i j * partialDeriv m w x * partialDeriv i u x *
    partialDeriv k (partialDeriv j v) x)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hanti i j, partialDeriv_comm hv i k]; ring

private lemma jacobiator_const_of_transpose_eq_neg_at {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) {f g h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    jacobiator (fun _ ↦ A) f g h x = 0 := by
  have hexpand : ∀ a b c : (Fin d → ℝ) → ℝ, ContDiffAt ℝ 2 b x → ContDiffAt ℝ 2 c x →
      noncanonicalBracket (fun _ ↦ A) a (noncanonicalBracket (fun _ ↦ A) b c) x =
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv k (partialDeriv i b) x * partialDeriv j c x) +
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv i b x * partialDeriv k (partialDeriv j c) x) := fun a b c hb hc ↦ by
    rw [noncanonicalBracket_apply, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [grad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [grad_apply, partialDeriv_noncanonicalBracket_const_at hb hc k,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [jacobiator_apply, hexpand f g h hg hh, hexpand g h f hh hf, hexpand h f g hf hg]
  have h1 := const_jacobi_pair_cancel_at hA (u := f) (v := g) (w := h) (x := x) hg
  have h2 := const_jacobi_pair_cancel_at hA (u := g) (v := h) (w := f) (x := x) hh
  have h3 := const_jacobi_pair_cancel_at hA (u := h) (v := f) (w := g) (x := x) hf
  linarith

/-- Pushforward invariance of the Jacobiator: if $\Psi$ is a local $C^2$ diffeomorphism near
$\Phi(\xi)$ with differentiable local inverse $\Phi$ at $\xi$ pushing $P_0$ to $P$ on a
neighborhood of $\Phi(\xi)$, then `jacobiator P f g h ξ = 0` follows from
`jacobiator P₀ (f ∘ Ψ) (g ∘ Ψ) (h ∘ Ψ) (Φ ξ) = 0`. -/
theorem jacobiator_pushforward_eq_zero {d : ℕ}
    (P₀ P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Φ Ψ : (Fin d → ℝ) → Fin d → ℝ) {ξ : Fin d → ℝ}
    {f g h : (Fin d → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f ξ) (hg : ContDiffAt ℝ 2 g ξ) (hh : ContDiffAt ℝ 2 h ξ)
    (hΦ_diff : DifferentiableAt ℝ Φ ξ)
    (hΨ_cont : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hleft : (Ψ ∘ Φ) =ᶠ[𝓝 ξ] id)
    (hright : (Φ ∘ Ψ) =ᶠ[𝓝 (Φ ξ)] id)
    (hP_push : ∀ᶠ yBar in 𝓝 (Φ ξ),
      (coordJacobianMatrix Ψ yBar * P₀ yBar) * (coordJacobianMatrix Ψ yBar).transpose =
        P (Ψ yBar))
    (hP₀_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun yBar ↦ P₀ yBar i j) (Φ ξ))
    (hP₀_jac : jacobiator P₀ (f ∘ Ψ) (g ∘ Ψ) (h ∘ Ψ) (Φ ξ) = 0) :
    jacobiator P f g h ξ = 0 := by
  have hΨ_pt : Ψ (Φ ξ) = ξ := hleft.self_of_nhds
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ ξ) := hΨ_cont.differentiableAt (by simp)
  have hΨ_tend : Filter.Tendsto Ψ (𝓝 (Φ ξ)) (𝓝 ξ) := by
    simpa only [hΨ_pt] using hΨ_diff.continuousAt.tendsto
  have hΨ_ev_diff : ∀ᶠ yBar in 𝓝 (Φ ξ), DifferentiableAt ℝ Ψ yBar :=
    (hΨ_cont.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hJ_id : coordJacobianMatrix Φ ξ * coordJacobianMatrix Ψ (Φ ξ) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcomp_a : ((fun u ↦ Φ u a) ∘ Ψ) =ᶠ[𝓝 (Φ ξ)] fun v ↦ v a :=
      hright.mono fun v hv ↦ congrFun hv a
    have hdiff_a : DifferentiableAt ℝ (fun u ↦ Φ u a) (Ψ (Φ ξ)) := by
      rw [hΨ_pt]; exact differentiableAt_pi.mp hΦ_diff a
    have hchain := partialDeriv_comp_vec hdiff_a hΨ_diff b
    rw [hΨ_pt, partialDeriv_congr_eventuallyEq b hcomp_a] at hchain
    have hsum_eq : (∑ x : Fin d, coordJacobianMatrix Φ ξ a x *
        coordJacobianMatrix Ψ (Φ ξ) x b) =
        partialDeriv b (fun v ↦ v a) (Φ ξ) := by
      rw [hchain]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [coordJacobianMatrix_apply, coordJacobianMatrix_apply]
    rw [hsum_eq]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, partialDeriv_coord_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
      exact partialDeriv_coord_of_ne (Ne.symm hab) _
  have hmul_id : ∀ z : Fin d → ℝ,
      (coordJacobianMatrix Ψ (Φ ξ)).transpose.mulVec
        ((coordJacobianMatrix Φ ξ).transpose.mulVec z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJ_id, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hterm : ∀ {u v w : (Fin d → ℝ) → ℝ},
      ContDiffAt ℝ 2 u ξ → ContDiffAt ℝ 2 v ξ → ContDiffAt ℝ 2 w ξ →
      noncanonicalBracket P u (noncanonicalBracket P v w) ξ =
        noncanonicalBracket P₀ (u ∘ Ψ) (noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ)) (Φ ξ) := by
    intro u v w hu hv hw
    have hu_bar : DifferentiableAt ℝ (u ∘ Ψ) (Φ ξ) := by
      have hu_ξ : DifferentiableAt ℝ u (Ψ (Φ ξ)) := by
        rw [hΨ_pt]; exact hu.differentiableAt (by simp)
      exact hu_ξ.comp (Φ ξ) hΨ_diff
    have hv_bar : ContDiffAt ℝ 2 (v ∘ Ψ) (Φ ξ) :=
      ContDiffAt.comp (Φ ξ) (by rwa [hΨ_pt]) hΨ_cont
    have hw_bar : ContDiffAt ℝ 2 (w ∘ Ψ) (Φ ξ) :=
      ContDiffAt.comp (Φ ξ) (by rwa [hΨ_pt]) hΨ_cont
    have hv_ev : ∀ᶠ yBar in 𝓝 (Φ ξ), DifferentiableAt ℝ v (Ψ yBar) :=
      hΨ_tend.eventually ((hv.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    have hw_ev : ∀ᶠ yBar in 𝓝 (Φ ξ), DifferentiableAt ℝ w (Ψ yBar) :=
      hΨ_tend.eventually ((hw.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    have hbr_bar : ∀ᶠ yBar in 𝓝 (Φ ξ),
        noncanonicalBracket P v w (Ψ yBar) = noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ) yBar := by
      filter_upwards [hP_push, hΨ_ev_diff, hv_ev, hw_ev] with yBar hpush hΨy hvy hwy
      rw [noncanonicalBracket_apply, ← hpush, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        transpose_coordJacobianMatrix_mulVec_grad hvy hΨy,
        transpose_coordJacobianMatrix_mulVec_grad hwy hΨy,
        noncanonicalBracket_apply]
    have hbr_ev : noncanonicalBracket P v w =ᶠ[𝓝 ξ]
        (noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ)) ∘ Φ := by
      have hpull := hΦ_diff.continuousAt.tendsto.eventually hbr_bar
      filter_upwards [hleft, hpull] with y hy_left hy_br
      change noncanonicalBracket P v w y = noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ) (Φ y)
      rw [← hy_br, Function.comp_apply] at *
      dsimp only [Function.comp_apply, id_eq] at hy_left
      rw [hy_left]
    have hG_diff : DifferentiableAt ℝ (noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ)) (Φ ξ) := by
      have hfn : noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ) =
          fun yBar ↦ ∑ i : Fin d, partialDeriv i (v ∘ Ψ) yBar *
            ∑ j : Fin d, P₀ yBar i j * partialDeriv j (w ∘ Ψ) yBar := funext fun yBar ↦ by
        simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply]
      rw [hfn]
      exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_partialDeriv hv_bar i).fun_mul
        (DifferentiableAt.fun_sum fun j _ ↦
          (hP₀_diff i j).fun_mul (differentiableAt_partialDeriv hw_bar j))
    have hu_ev : u =ᶠ[𝓝 ξ] (u ∘ Ψ) ∘ Φ :=
      hleft.mono fun y hy ↦ by dsimp only [Function.comp_apply, id_eq] at hy ⊢; rw [hy]
    have hgrad_u : grad u ξ =
        (coordJacobianMatrix Φ ξ).transpose.mulVec (grad (u ∘ Ψ) (Φ ξ)) := by
      rw [transpose_coordJacobianMatrix_mulVec_grad hu_bar hΦ_diff]
      ext i; exact partialDeriv_congr_eventuallyEq i hu_ev
    have hgrad_vw : grad (noncanonicalBracket P v w) ξ =
        (coordJacobianMatrix Φ ξ).transpose.mulVec
          (grad (noncanonicalBracket P₀ (v ∘ Ψ) (w ∘ Ψ)) (Φ ξ)) := by
      rw [transpose_coordJacobianMatrix_mulVec_grad hG_diff hΦ_diff]
      ext i; exact partialDeriv_congr_eventuallyEq i hbr_ev
    have hP_at : P ξ =
        (coordJacobianMatrix Ψ (Φ ξ) * P₀ (Φ ξ)) * (coordJacobianMatrix Ψ (Φ ξ)).transpose := by
      have h0 := hP_push.self_of_nhds
      rw [hΨ_pt] at h0; exact h0.symm
    rw [noncanonicalBracket_apply, hgrad_u, hgrad_vw, hP_at, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hmul_id, hmul_id, noncanonicalBracket_apply]
  rw [jacobiator_apply, hterm hf hg hh, hterm hg hh hf, hterm hh hf hg, ← jacobiator_apply]
  exact hP₀_jac

private lemma contDiffAt_miuraInv (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), ContDiffAt ℝ 2 (hbar k r) ξBar) :
    ContDiffAt ℝ 2 (miuraInv blockLen hα s hs hbar) ξBar := by
  rw [contDiffAt_pi]
  intro idx
  have hcoord : ∀ idx₀ : Fin ((n + n) + m * α),
      ContDiffAt ℝ 2 (fun yBar : Fin ((n + n) + m * α) → ℝ ↦ yBar idx₀) ξBar := fun idx₀ ↦
    ((contDiff_pi.mp contDiff_id idx₀).of_le le_top).contDiffAt
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩
  · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extLamIdx p)) =
        fun yBar ↦ yBar (extLamIdx p) := funext fun yBar ↦ by
      rw [← extLamCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
        extLamCoord_miuraInv, extLamCoord_apply]
    rw [hfn]; exact hcoord (extLamIdx p)
  · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extMuIdx p)) =
        fun yBar ↦ yBar (extLamIdx p) ^ s * yBar (extMuIdx p) := funext fun yBar ↦ by
      rw [← extMuCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
        extMuCoord_miuraInv, extLamCoord_apply, extMuCoord_apply]
    rw [hfn]; exact ((hcoord (extLamIdx p)).pow s).mul (hcoord (extMuIdx p))
  · by_cases hj : j.val < s
    · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx k j)) =
          hbar k ⟨s - 1 - j.val, by have := hα k; omega⟩ := funext fun yBar ↦ by
        rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
          extCasimirCoord_miuraInv]
        simp only [hj, ↓reduceIte]
      rw [hfn]; exact hhbar k ⟨s - 1 - j.val, by have := hα k; omega⟩
    · have hfn : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx k j)) =
          fun yBar ↦ yBar (extCasimirIdx k j) := funext fun yBar ↦ by
        rw [← extCasimirCoord_apply (n := n) k j (miuraInv blockLen hα s hs hbar yBar),
          extCasimirCoord_miuraInv]
        simp only [hj, ↓reduceIte, extCasimirCoord_apply]
      rw [hfn]; exact hcoord (extCasimirIdx k j)

private lemma miuraInv_comp_miuraMap_eventuallyEq (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    (miuraInv blockLen hα s hs hbar ∘ miuraMap blockLen hα s hs h) =ᶠ[𝓝 ξ] id := by
  have hdiff_map := differentiableAt_miuraMap blockLen hα s hs h hlam hh
  have hlam_ev : ∀ᶠ y in 𝓝 ξ, ∀ p : Fin n, extLamCoord p y ≠ 0 :=
    Filter.eventually_all.mpr fun p ↦
      (differentiableAt_extLamCoord p ξ).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (hlam p))
  have hdet_ev := eventually_isUnit_det_blockSepMatrix blockLen hsum φ hdet hφ
  have hbar_ev := hdiff_map.continuousAt.tendsto.eventually hbar_curve
  filter_upwards [hlam_ev, hdet_ev, hcurve, hbar_ev] with y hy_lam hy_det hy_h hy_hbar
  exact miuraInv_left_inv blockLen hsum hα s hs φ₀ φ h hbar hy_lam hy_det hy_h hy_hbar

/-- Every compatible Poisson tensor $\pi_s$ ($0 \le s \le \alpha$) satisfies the Jacobi identity
at every regular point $\xi$ of the block separation curves. -/
theorem multiHamiltonianPoissonMatrix_jacobiator_eq_zero (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, ContDiffAt ℝ 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), ContDiffAt ℝ 1
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), ContDiffAt ℝ 1 (h k r) ξ)
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)),
      ContDiffAt ℝ 2 (hbar k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
        (fun k j ↦ extCasimirCoord k j yBar) = 0)
    {f g_fun h_fun : (Fin ((n + n) + m * α) → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f ξ) (hg : ContDiffAt ℝ 2 g_fun ξ) (hh_fn : ContDiffAt ℝ 2 h_fun ξ) :
    jacobiator (multiHamiltonianPoissonMatrix blockLen hα s hs h) f g_fun h_fun ξ = 0 := by
  have hφ₀_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ] := fun i ↦ (hφ₀ i).differentiableAt one_ne_zero
  have hφ_diff : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ] :=
    fun k i ↦ (hφ k i).differentiableAt one_ne_zero
  have hh_diff : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ :=
    fun k r ↦ (hh k r).differentiableAt one_ne_zero
  have hhbar_diff : ∀ (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar k r) (miuraMap blockLen hα s hs h ξ) :=
    fun k r ↦ (hhbar k r).differentiableAt (by simp)
  have hΦ_diff := differentiableAt_miuraMap blockLen hα s hs h hlam hh_diff
  have hΨ_cont := contDiffAt_miuraInv blockLen hα s hs hbar hhbar
  have hΨ_diff := hΨ_cont.differentiableAt (by simp)
  have hleft := miuraInv_comp_miuraMap_eventuallyEq blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ_diff hh_diff hcurve hbar_curve
  have hright := miuraMap_comp_miuraInv_eventuallyEq blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ_diff hhbar_diff hcurve hbar_curve
  have hΨ_pt : miuraInv blockLen hα s hs hbar (miuraMap blockLen hα s hs h ξ) = ξ :=
    hleft.self_of_nhds
  have hΨ_tend : Filter.Tendsto (miuraInv blockLen hα s hs hbar)
      (𝓝 (miuraMap blockLen hα s hs h ξ)) (𝓝 ξ) := by
    simpa only [hΨ_pt] using hΨ_diff.continuousAt.tendsto
  have huv_tend : ∀ i : Fin n, Filter.Tendsto
      (fun yBar ↦ (![extLamCoord i (miuraInv blockLen hα s hs hbar yBar),
        extMuCoord i (miuraInv blockLen hα s hs hbar yBar)] : Fin 2 → ℝ))
      (𝓝 (miuraMap blockLen hα s hs h ξ)) (𝓝 ![extLamCoord i ξ, extMuCoord i ξ]) := fun i ↦ by
    have hcont_pair : Continuous (fun y : Fin ((n + n) + m * α) → ℝ ↦
        (![extLamCoord i y, extMuCoord i y] : Fin 2 → ℝ)) :=
      continuous_pi fun ⟨j, hj⟩ ↦ by
        rcases j with _ | _ | _
        · exact continuous_iff_continuousAt.mpr fun y ↦
            (differentiableAt_extLamCoord i y).continuousAt
        · exact continuous_iff_continuousAt.mpr fun y ↦
            (differentiableAt_extMuCoord i y).continuousAt
        · omega
    exact (hcont_pair.continuousAt.tendsto).comp hΨ_tend
  have hlam_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      ∀ p : Fin n, extLamCoord p (miuraInv blockLen hα s hs hbar yBar) ≠ 0 :=
    hΨ_tend.eventually (Filter.eventually_all.mpr fun p ↦
      (differentiableAt_extLamCoord p ξ).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (hlam p)))
  have hdet_ev := hΨ_tend.eventually (eventually_isUnit_det_blockSepMatrix blockLen hsum φ hdet
    hφ_diff)
  have hφ₀_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
        ![extLamCoord i (miuraInv blockLen hα s hs hbar yBar),
          extMuCoord i (miuraInv blockLen hα s hs hbar yBar)] :=
    Filter.eventually_all.mpr fun i ↦ (huv_tend i).eventually
      (((hφ₀ i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hφ_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ (k : Fin m) (i : Fin n),
      DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
        ![extLamCoord i (miuraInv blockLen hα s hs hbar yBar),
          extMuCoord i (miuraInv blockLen hα s hs hbar yBar)] :=
    Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun i ↦ (huv_tend i).eventually
      (((hφ k i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hh_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      ∀ (k : Fin m) (r : Fin (blockLen k)),
        DifferentiableAt ℝ (h k r) (miuraInv blockLen hα s hs hbar yBar) :=
    hΨ_tend.eventually (Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun r ↦
      ((hh k r).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hhbar_ev : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) yBar :=
    Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun r ↦
      ((hhbar k r).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have hcurve_ev := hΨ_tend.eventually hcurve.eventually_nhds
  have hbar_curve_ev := hbar_curve.eventually_nhds
  have hP_push : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ),
      (coordJacobianMatrix (miuraInv blockLen hα s hs hbar) yBar * piZeroMatrix n m α) *
        (coordJacobianMatrix (miuraInv blockLen hα s hs hbar) yBar).transpose =
      multiHamiltonianPoissonMatrix blockLen hα s hs h
        (miuraInv blockLen hα s hs hbar yBar) := by
    filter_upwards [hright, hlam_ev, hdet_ev, hφ₀_ev, hφ_ev, hh_ev, hhbar_ev, hcurve_ev,
      hbar_curve_ev] with yBar hy_right hy_lam hy_det hy_φ₀ hy_φ hy_h hy_hbar hy_c hy_bc
    dsimp only [Function.comp_apply, id_eq] at hy_right
    have hy_hbar' : ∀ (k : Fin m) (r : Fin (blockLen k)),
        DifferentiableAt ℝ (hbar k r)
          (miuraMap blockLen hα s hs h (miuraInv blockLen hα s hs hbar yBar)) := by
      rw [hy_right]; exact hy_hbar
    have hy_bc' : ∀ᶠ zBar in 𝓝
        (miuraMap blockLen hα s hs h (miuraInv blockLen hα s hs hbar yBar)),
        ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
          (extLamCoord i zBar) (extMuCoord i zBar) (fun k r ↦ hbar k r zBar)
          (fun k j ↦ extCasimirCoord k j zBar) = 0 := by
      rw [hy_right]; exact hy_bc
    have hpf := multiHamiltonianPoissonMatrix_eq_pushforward blockLen hsum hα s hs φ₀ φ h hbar
      hy_lam hy_det hy_φ₀ hy_φ hy_h hy_hbar' hy_c hy_bc'
    rwa [hy_right] at hpf
  refine jacobiator_pushforward_eq_zero (fun _ ↦ piZeroMatrix n m α)
    (multiHamiltonianPoissonMatrix blockLen hα s hs h)
    (miuraMap blockLen hα s hs h) (miuraInv blockLen hα s hs hbar)
    hf hg hh_fn hΦ_diff hΨ_cont hleft hright hP_push
    (fun _ _ ↦ differentiableAt_const _) ?_
  exact jacobiator_const_of_transpose_eq_neg_at (piZeroMatrix_transpose n m α)
    (ContDiffAt.comp _ (by rwa [hΨ_pt]) hΨ_cont)
    (ContDiffAt.comp _ (by rwa [hΨ_pt]) hΨ_cont)
    (ContDiffAt.comp _ (by rwa [hΨ_pt]) hΨ_cont)

end MultiHamiltonian

end Papers.arxiv_2401_04673
