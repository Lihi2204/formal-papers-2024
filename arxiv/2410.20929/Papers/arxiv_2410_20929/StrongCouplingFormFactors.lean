module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.BetheThermal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Gaudin Norm, Korepin–Slavnov Form Factor, and Strong-Coupling Limit

Formalization of Section 3 (`Correlations and form factors`) and Subsection 3.1
(`Strongly repulsive case`, `main.tex:209–308`) of Sant'Ana and Liu (`arXiv:2410.20929v4`),
proving every $\gamma \to \infty$ asymptotic step from the Lieb–Liniger kernel and Korepin–Slavnov
matrix determinant to the Tonks–Girardeau form factor limit under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Gaudin Matrix, Norm, Korepin–Slavnov Matrix, and Form Factors -/

/-- Gaudin matrix $\mathbb{M}(\boldsymbol{\lambda})$ of size $N \times N$, with entries
$\mathbb{M}_{jk}(\boldsymbol{\lambda}) =
\delta_{jk}\left(L + \sum_{\ell=1}^N K(\lambda_j - \lambda_\ell)\right) -
K(\lambda_j - \lambda_k)$. -/
def gaudinMatrix {N : ℕ} (lam : Fin N → ℝ) (L γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    (if j = k then L + ∑ l : Fin N, scatteringKernel γ (lam j - lam l) else 0) -
      scatteringKernel γ (lam j - lam k)

/-- Unapplied defining equation for `gaudinMatrix`. -/
theorem gaudinMatrix_def {N : ℕ} :
    @gaudinMatrix N = fun lam L γ ↦
      Matrix.of fun j k ↦
        (if j = k then L + ∑ l : Fin N, scatteringKernel γ (lam j - lam l) else 0) -
          scatteringKernel γ (lam j - lam k) := by
  ext lam L γ j k
  simp [gaudinMatrix]

/-- Entrywise evaluation of `gaudinMatrix`. -/
@[simp]
theorem gaudinMatrix_apply {N : ℕ} (lam : Fin N → ℝ) (L γ : ℝ) (j k : Fin N) :
    gaudinMatrix lam L γ j k =
      (if j = k then L + ∑ l : Fin N, scatteringKernel γ (lam j - lam l) else 0) -
        scatteringKernel γ (lam j - lam k) := by
  simp [gaudinMatrix]

/-- Squared Gaudin norm $\|\boldsymbol{\lambda}\|^2 = \gamma^N \prod_{j > k}
\frac{(\lambda_j - \lambda_k)^2 + \gamma^2}{(\lambda_j - \lambda_k)^2}
\det \mathbb{M}(\boldsymbol{\lambda})$. -/
def gaudinNormSq {N : ℕ} (lam : Fin N → ℝ) (L γ : ℝ) : ℝ :=
  γ ^ N *
    (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) / (lam j - lam k) ^ 2) *
    (gaudinMatrix lam L γ).det

/-- Definitional equation for `gaudinNormSq`. -/
theorem gaudinNormSq_def {N : ℕ} (lam : Fin N → ℝ) (L γ : ℝ) :
    gaudinNormSq lam L γ =
      γ ^ N *
        (∏ j : Fin N, ∏ k ∈ Finset.Iio j,
          ((lam j - lam k) ^ 2 + γ ^ 2) / (lam j - lam k) ^ 2) *
        (gaudinMatrix lam L γ).det := by
  simp [gaudinNormSq]

/-- Evaluation of `gaudinNormSq`. -/
@[simp]
theorem gaudinNormSq_apply {N : ℕ} (lam : Fin N → ℝ) (L γ : ℝ) :
    gaudinNormSq lam L γ =
      γ ^ N *
        (∏ j : Fin N, ∏ k ∈ Finset.Iio j,
          ((lam j - lam k) ^ 2 + γ ^ 2) / (lam j - lam k) ^ 2) *
        (gaudinMatrix lam L γ).det := by
  simp [gaudinNormSq]

/-- Korepin–Slavnov auxiliary rational product
$\mathcal{V}_j^+ = \frac{\prod_{\ell=1}^{N-1} (\mu_\ell - \lambda_j + i\gamma)}
{\prod_{\ell=1}^N (\lambda_\ell - \lambda_j + i\gamma)}$. -/
def korepinSlavnovVPlus {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) : ℂ :=
  let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
  (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) /
    (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ)))

/-- Definitional equation for `korepinSlavnovVPlus`. -/
theorem korepinSlavnovVPlus_def {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) :
    korepinSlavnovVPlus mu lam γ j =
      let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) /
        (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) := by
  simp [korepinSlavnovVPlus]

/-- Evaluation of `korepinSlavnovVPlus`. -/
@[simp]
theorem korepinSlavnovVPlus_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) :
    korepinSlavnovVPlus mu lam γ j =
      let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) /
        (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) := by
  simp [korepinSlavnovVPlus]

/-- Korepin–Slavnov auxiliary rational product
$\mathcal{V}_j^- = \frac{\prod_{\ell=1}^{N-1} (\mu_\ell - \lambda_j - i\gamma)}
{\prod_{\ell=1}^N (\lambda_\ell - \lambda_j - i\gamma)}$. -/
def korepinSlavnovVMinus {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) : ℂ :=
  let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
  (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) /
    (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ)))

/-- Definitional equation for `korepinSlavnovVMinus`. -/
theorem korepinSlavnovVMinus_def {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) :
    korepinSlavnovVMinus mu lam γ j =
      let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) /
        (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) := by
  simp [korepinSlavnovVMinus]

/-- Evaluation of `korepinSlavnovVMinus`. -/
@[simp]
theorem korepinSlavnovVMinus_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j : Fin (N - 1)) :
    korepinSlavnovVMinus mu lam γ j =
      let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) /
        (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) := by
  simp [korepinSlavnovVMinus]

/-- Korepin–Slavnov matrix $\mathcal{U}(\boldsymbol{\mu}, \boldsymbol{\lambda})$ of size
$(N - 1) \times (N - 1)$. -/
def korepinSlavnovU {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  Matrix.of fun j k ↦
    let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
    let k₀ : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le N 1)⟩
    let last₀ : Fin N :=
      ⟨N - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (Nat.sub_le N 1)) Nat.one_pos⟩
    (if j = k then
        (korepinSlavnovVPlus mu lam γ j - korepinSlavnovVMinus mu lam γ j) / Complex.I
      else 0) +
      (((∏ l : Fin (N - 1), (mu l - lam j₀)) /
          (∏ l ∈ Finset.univ.erase j₀, (lam l - lam j₀)) : ℝ) : ℂ) *
        ((scatteringKernel γ (lam j₀ - lam k₀) -
            scatteringKernel γ (lam last₀ - lam k₀) : ℝ) : ℂ)

/-- Unapplied defining equation for `korepinSlavnovU`. -/
theorem korepinSlavnovU_def {N : ℕ} :
    @korepinSlavnovU N = fun mu lam γ ↦
      Matrix.of fun j k ↦
        let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
        let k₀ : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le N 1)⟩
        let last₀ : Fin N :=
          ⟨N - 1,
            Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (Nat.sub_le N 1)) Nat.one_pos⟩
        (if j = k then
            (korepinSlavnovVPlus mu lam γ j - korepinSlavnovVMinus mu lam γ j) / Complex.I
          else 0) +
          (((∏ l : Fin (N - 1), (mu l - lam j₀)) /
              (∏ l ∈ Finset.univ.erase j₀, (lam l - lam j₀)) : ℝ) : ℂ) *
            ((scatteringKernel γ (lam j₀ - lam k₀) -
                scatteringKernel γ (lam last₀ - lam k₀) : ℝ) : ℂ) := by
  ext mu lam γ j k
  simp [korepinSlavnovU]

/-- Entrywise evaluation of `korepinSlavnovU`. -/
@[simp]
theorem korepinSlavnovU_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (γ : ℝ)
    (j k : Fin (N - 1)) :
    korepinSlavnovU mu lam γ j k =
      let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
      let k₀ : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le N 1)⟩
      let last₀ : Fin N :=
        ⟨N - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (Nat.sub_le N 1)) Nat.one_pos⟩
      (if j = k then
          (korepinSlavnovVPlus mu lam γ j - korepinSlavnovVMinus mu lam γ j) / Complex.I
        else 0) +
        (((∏ l : Fin (N - 1), (mu l - lam j₀)) /
            (∏ l ∈ Finset.univ.erase j₀, (lam l - lam j₀)) : ℝ) : ℂ) *
          ((scatteringKernel γ (lam j₀ - lam k₀) -
              scatteringKernel γ (lam last₀ - lam k₀) : ℝ) : ℂ) := by
  simp [korepinSlavnovU]

/-- Finite-coupling Lieb–Liniger squared one-body field form factor
$|\langle \boldsymbol{\mu} | \Psi(0) | \boldsymbol{\lambda} \rangle|^2$. -/
def liebLinigerFormFactorSq {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L γ : ℝ) : ℝ :=
  γ ^ (2 * N - 1) *
    ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) ^ 2) /
      (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) *
    (Complex.normSq (korepinSlavnovU mu lam γ).det /
      (gaudinNormSq mu L γ * gaudinNormSq lam L γ))

/-- Definitional equation for `liebLinigerFormFactorSq`. -/
theorem liebLinigerFormFactorSq_def {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L γ : ℝ) :
    liebLinigerFormFactorSq mu lam L γ =
      γ ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) *
        (Complex.normSq (korepinSlavnovU mu lam γ).det /
          (gaudinNormSq mu L γ * gaudinNormSq lam L γ)) := by
  simp [liebLinigerFormFactorSq]

/-- Evaluation of `liebLinigerFormFactorSq`. -/
@[simp]
theorem liebLinigerFormFactorSq_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L γ : ℝ) :
    liebLinigerFormFactorSq mu lam L γ =
      γ ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) *
        (Complex.normSq (korepinSlavnovU mu lam γ).det /
          (gaudinNormSq mu L γ * gaudinNormSq lam L γ)) := by
  simp [liebLinigerFormFactorSq]

/-- Strong-coupling (Tonks–Girardeau) squared one-body form factor limit
$\frac{2^{2(N-1)}}{L^{2N-1}} \frac{\prod_{j>k}^N (\lambda_j - \lambda_k)^2
\prod_{j>k}^{N-1} (\mu_j - \mu_k)^2}{\prod_{j=1}^N \prod_{k=1}^{N-1} (\lambda_j - \mu_k)^2}$. -/
def tonksGirardeauFormFactorSq {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
    ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
        (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
      (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2))

/-- Definitional equation for `tonksGirardeauFormFactorSq`. -/
theorem tonksGirardeauFormFactorSq_def {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) :
    tonksGirardeauFormFactorSq mu lam L =
      (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
            (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) := by
  simp [tonksGirardeauFormFactorSq]

/-- Evaluation of `tonksGirardeauFormFactorSq`. -/
@[simp]
theorem tonksGirardeauFormFactorSq_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) :
    tonksGirardeauFormFactorSq mu lam L =
      (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
            (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) := by
  simp [tonksGirardeauFormFactorSq]

/-- Unadjusted strong-coupling form-factor expression written in `main.tex:307` of
`arXiv:2410.20929v4`, with prefactor $(2 / L)^{2N-1}$ instead of $2^{2(N-1)} / L^{2N-1}$. -/
def tonksGirardeauFormFactorSqPaper {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) : ℝ :=
  (2 / L) ^ (2 * N - 1) *
    ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
        (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
      (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2))

/-- Definitional equation for `tonksGirardeauFormFactorSqPaper`. -/
theorem tonksGirardeauFormFactorSqPaper_def {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) :
    tonksGirardeauFormFactorSqPaper mu lam L =
      (2 / L) ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
            (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) := by
  simp [tonksGirardeauFormFactorSqPaper]

/-- Evaluation of `tonksGirardeauFormFactorSqPaper`. -/
@[simp]
theorem tonksGirardeauFormFactorSqPaper_apply {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) :
    tonksGirardeauFormFactorSqPaper mu lam L =
      (2 / L) ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
            (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)) := by
  simp [tonksGirardeauFormFactorSqPaper]

/-- For `1 ≤ N`, the unadjusted `main.tex:307` expression differs from the true strong-coupling
limit by an overall factor of `2`. -/
theorem tonksGirardeauFormFactorSqPaper_eq_two_mul {N : ℕ} (hN : 1 ≤ N)
    (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) :
    tonksGirardeauFormFactorSqPaper mu lam L = 2 * tonksGirardeauFormFactorSq mu lam L := by
  have hpow : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
  simp only [tonksGirardeauFormFactorSqPaper_apply, tonksGirardeauFormFactorSq_apply, div_pow,
    hpow, pow_succ]
  ring

/-! ### 2. Strong-Coupling ($\gamma \to \infty$) Asymptotic Limits -/

private lemma tendsto_finset_sum {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun γ ↦ ∑ i ∈ s, f i γ) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod {ι M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (s : Finset ι) {f : ι → ℝ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun γ ↦ ∏ i ∈ s, f i γ) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_const_div_atTop (c : ℝ) :
    Tendsto (fun γ : ℝ ↦ c / γ) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

private lemma tendsto_const_div_sq_atTop (c : ℝ) :
    Tendsto (fun γ : ℝ ↦ c / γ ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun γ : ℝ ↦ (c / γ) * (1 / γ)) atTop (𝓝 (0 * 0)) :=
    (tendsto_const_div_atTop c).mul (tendsto_const_div_atTop 1)
  rw [mul_zero] at h
  refine h.congr fun γ ↦ ?_
  ring

/-- Leading $\gamma \to \infty$ asymptotic $\gamma K(\lambda) \to 2$ of the Lieb–Liniger kernel. -/
theorem tendsto_scatteringKernel_mul_gamma (x : ℝ) :
    Tendsto (fun γ : ℝ ↦ γ * scatteringKernel γ x) atTop (𝓝 2) := by
  have hden : Tendsto (fun γ : ℝ ↦ (x / γ) ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
    ((tendsto_const_div_atTop x).pow 2).add tendsto_const_nhds
  rw [zero_pow (by decide), zero_add] at hden
  have hlim : Tendsto (fun γ : ℝ ↦ 2 / ((x / γ) ^ 2 + 1)) atTop (𝓝 (2 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.ne'
  simp only [scatteringKernel_apply]
  field_simp [hγ0]

/-- Cubic strong-coupling cancellation
$\gamma^3 [K(x) - K(y)] \to 2(y^2 - x^2)$ as $\gamma \to \infty$. -/
theorem tendsto_scatteringKernel_diff_mul_gamma_cube (x y : ℝ) :
    Tendsto (fun γ : ℝ ↦ γ ^ 3 * (scatteringKernel γ x - scatteringKernel γ y)) atTop
      (𝓝 (2 * (y ^ 2 - x ^ 2))) := by
  have hdenx : Tendsto (fun γ : ℝ ↦ (x / γ) ^ 2 + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop x).pow 2).add tendsto_const_nhds
  have hdeny : Tendsto (fun γ : ℝ ↦ (y / γ) ^ 2 + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop y).pow 2).add tendsto_const_nhds
  have hlim :
      Tendsto (fun γ : ℝ ↦ 2 * (y ^ 2 - x ^ 2) / (((x / γ) ^ 2 + 1) * ((y / γ) ^ 2 + 1)))
        atTop (𝓝 (2 * (y ^ 2 - x ^ 2) / (1 * 1))) :=
    tendsto_const_nhds.div (hdenx.mul hdeny) (by norm_num)
  rw [mul_one, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hx : x ^ 2 + γ ^ 2 ≠ 0 := by positivity
  have hy : y ^ 2 + γ ^ 2 ≠ 0 := by positivity
  simp only [scatteringKernel_apply]
  field_simp [hγ0, hx, hy]
  ring

private lemma tendsto_scatteringKernel_diff_mul_gamma (x y : ℝ) :
    Tendsto (fun γ : ℝ ↦ γ * (scatteringKernel γ x - scatteringKernel γ y)) atTop (𝓝 0) := by
  have h :
      Tendsto (fun γ : ℝ ↦ (1 / γ ^ 2) * (γ ^ 3 * (scatteringKernel γ x - scatteringKernel γ y)))
        atTop (𝓝 (0 * (2 * (y ^ 2 - x ^ 2)))) :=
    (tendsto_const_div_sq_atTop 1).mul (tendsto_scatteringKernel_diff_mul_gamma_cube x y)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp [hγ0]

private lemma tendsto_ofReal_const_div_atTop (c : ℝ) :
    Tendsto (fun γ : ℝ ↦ ((c : ℂ) / (γ : ℂ))) atTop (𝓝 0) := by
  have h : Tendsto (fun γ : ℝ ↦ ((c / γ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_div_atTop c)
  simpa [Complex.ofReal_div] using h

/-- Strong-coupling asymptotic $\gamma \mathcal{V}_j^+ \to -i$ as $\gamma \to \infty$. -/
theorem tendsto_korepinSlavnovVPlus_mul_gamma {N : ℕ} (mu : Fin (N - 1) → ℝ)
    (lam : Fin N → ℝ) (j : Fin (N - 1)) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) * korepinSlavnovVPlus mu lam γ j) atTop (𝓝 (-Complex.I)) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt (Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1))
  let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
  have hnum :
      Tendsto
        (fun γ : ℝ ↦ ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I))
        atTop (𝓝 (∏ _l : Fin (N - 1), (0 + Complex.I))) :=
    tendsto_finset_prod Finset.univ fun l _ ↦
      (tendsto_ofReal_const_div_atTop (mu l - lam j₀)).add tendsto_const_nhds
  have hden :
      Tendsto
        (fun γ : ℝ ↦ ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I))
        atTop (𝓝 (∏ _l : Fin N, (0 + Complex.I))) :=
    tendsto_finset_prod Finset.univ fun l _ ↦
      (tendsto_ofReal_const_div_atTop (lam l - lam j₀)).add tendsto_const_nhds
  simp only [zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnum hden
  have hden_ne : Complex.I ^ N ≠ 0 := pow_ne_zero N Complex.I_ne_zero
  have hlim :
      Tendsto
        (fun γ : ℝ ↦
          (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I)) /
            (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I)))
        atTop (𝓝 (Complex.I ^ (N - 1) / Complex.I ^ N)) :=
    hnum.div hden hden_ne
  have hI : Complex.I ^ (N - 1) / Complex.I ^ N = -Complex.I := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    have hpow_ne : Complex.I ^ (N - 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    calc
      Complex.I ^ (N - 1) / Complex.I ^ N
          = Complex.I ^ (N - 1) / (Complex.I ^ (N - 1) * Complex.I) := by
            nth_rw 2 [hN1]
            rw [pow_succ]
      _ = Complex.I⁻¹ := by rw [div_mul_eq_div_div, div_self hpow_ne, one_div]
      _ = -Complex.I := Complex.inv_I
  rw [hI] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hnum_eq :
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) =
        (γ : ℂ) ^ (N - 1) *
          ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I) := by
    calc
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ)))
          = ∏ l : Fin (N - 1),
              ((γ : ℂ) * (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I)) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [hγc]
      _ = (γ : ℂ) ^ (N - 1) *
            ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden_eq :
      (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ))) =
        (γ : ℂ) ^ N *
          ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I) := by
    calc
      (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) + Complex.I * (γ : ℂ)))
          = ∏ l : Fin N,
              ((γ : ℂ) * (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I)) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [hγc]
      _ = (γ : ℂ) ^ N *
            ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) + Complex.I) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [korepinSlavnovVPlus_def, j₀]
  rw [hnum_eq, hden_eq]
  have hN1 : (γ : ℂ) * (γ : ℂ) ^ (N - 1) = (γ : ℂ) ^ N := by
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    calc
      (γ : ℂ) * (γ : ℂ) ^ (N - 1) = (γ : ℂ) ^ ((N - 1) + 1) := (pow_succ' (γ : ℂ) (N - 1)).symm
      _ = (γ : ℂ) ^ N := by rw [hN_eq]
  rw [← mul_div_assoc, ← mul_assoc, hN1, mul_div_mul_left _ _ (pow_ne_zero N hγc)]

/-- Strong-coupling asymptotic $\gamma \mathcal{V}_j^- \to i$ as $\gamma \to \infty$. -/
theorem tendsto_korepinSlavnovVMinus_mul_gamma {N : ℕ} (mu : Fin (N - 1) → ℝ)
    (lam : Fin N → ℝ) (j : Fin (N - 1)) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) * korepinSlavnovVMinus mu lam γ j) atTop (𝓝 Complex.I) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt (Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1))
  let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
  have hnum :
      Tendsto
        (fun γ : ℝ ↦ ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I))
        atTop (𝓝 (∏ _l : Fin (N - 1), (0 - Complex.I))) :=
    tendsto_finset_prod Finset.univ fun l _ ↦
      (tendsto_ofReal_const_div_atTop (mu l - lam j₀)).sub tendsto_const_nhds
  have hden :
      Tendsto
        (fun γ : ℝ ↦ ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I))
        atTop (𝓝 (∏ _l : Fin N, (0 - Complex.I))) :=
    tendsto_finset_prod Finset.univ fun l _ ↦
      (tendsto_ofReal_const_div_atTop (lam l - lam j₀)).sub tendsto_const_nhds
  simp only [zero_sub, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnum hden
  have hden_ne : (-Complex.I) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr Complex.I_ne_zero)
  have hlim :
      Tendsto
        (fun γ : ℝ ↦
          (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I)) /
            (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I)))
        atTop (𝓝 ((-Complex.I) ^ (N - 1) / (-Complex.I) ^ N)) :=
    hnum.div hden hden_ne
  have hI : (-Complex.I) ^ (N - 1) / (-Complex.I) ^ N = Complex.I := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    have hpow_ne : (-Complex.I) ^ (N - 1) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    calc
      (-Complex.I) ^ (N - 1) / (-Complex.I) ^ N
          = (-Complex.I) ^ (N - 1) / ((-Complex.I) ^ (N - 1) * -Complex.I) := by
            nth_rw 2 [hN1]
            rw [pow_succ]
      _ = (-Complex.I)⁻¹ := by rw [div_mul_eq_div_div, div_self hpow_ne, one_div]
      _ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
  rw [hI] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hnum_eq :
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) =
        (γ : ℂ) ^ (N - 1) *
          ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I) := by
    calc
      (∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ)))
          = ∏ l : Fin (N - 1),
              ((γ : ℂ) * (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I)) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [hγc]
      _ = (γ : ℂ) ^ (N - 1) *
            ∏ l : Fin (N - 1), (((mu l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden_eq :
      (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ))) =
        (γ : ℂ) ^ N *
          ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I) := by
    calc
      (∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) - Complex.I * (γ : ℂ)))
          = ∏ l : Fin N,
              ((γ : ℂ) * (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I)) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [hγc]
      _ = (γ : ℂ) ^ N *
            ∏ l : Fin N, (((lam l - lam j₀ : ℝ) : ℂ) / (γ : ℂ) - Complex.I) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [korepinSlavnovVMinus_def, j₀]
  rw [hnum_eq, hden_eq]
  have hN1 : (γ : ℂ) * (γ : ℂ) ^ (N - 1) = (γ : ℂ) ^ N := by
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    calc
      (γ : ℂ) * (γ : ℂ) ^ (N - 1) = (γ : ℂ) ^ ((N - 1) + 1) := (pow_succ' (γ : ℂ) (N - 1)).symm
      _ = (γ : ℂ) ^ N := by rw [hN_eq]
  rw [← mul_div_assoc, ← mul_assoc, hN1, mul_div_mul_left _ _ (pow_ne_zero N hγc)]

/-- Strong-coupling asymptotic
$\gamma^{N-1} \det \mathcal{U}(\boldsymbol{\mu}, \boldsymbol{\lambda}) \to (-2)^{N-1}$
as $\gamma \to \infty$. -/
private lemma tendsto_korepinSlavnovU_det_scaled {N : ℕ} (mu : Fin (N - 1) → ℝ)
    (lam : Fin N → ℝ) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) ^ (N - 1) * (korepinSlavnovU mu lam γ).det)
      atTop (𝓝 ((-2 : ℂ) ^ (N - 1))) := by
  have hentry :
      Tendsto (fun γ : ℝ ↦ (γ : ℂ) • korepinSlavnovU mu lam γ)
        atTop (𝓝 ((-2 : ℂ) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ))) := by
    refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩
    let k₀ : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le N 1)⟩
    let last₀ : Fin N :=
      ⟨N - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (Nat.sub_le N 1)) Nat.one_pos⟩
    let c : ℂ :=
      (((∏ l : Fin (N - 1), (mu l - lam j₀)) /
          (∏ l ∈ Finset.univ.erase j₀, (lam l - lam j₀)) : ℝ) : ℂ)
    have hoff :
        Tendsto
          (fun γ : ℝ ↦
            c * (((γ *
              (scatteringKernel γ (lam j₀ - lam k₀) -
                scatteringKernel γ (lam last₀ - lam k₀)) : ℝ)) : ℂ))
          atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_scatteringKernel_diff_mul_gamma (lam j₀ - lam k₀) (lam last₀ - lam k₀)))
    rw [mul_zero] at hoff
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hdiag :
          Tendsto
            (fun γ : ℝ ↦
              ((γ : ℂ) * korepinSlavnovVPlus mu lam γ j -
                  (γ : ℂ) * korepinSlavnovVMinus mu lam γ j) / Complex.I)
            atTop (𝓝 ((-Complex.I - Complex.I) / Complex.I)) :=
        ((tendsto_korepinSlavnovVPlus_mul_gamma mu lam j).sub
          (tendsto_korepinSlavnovVMinus_mul_gamma mu lam j)).div_const Complex.I
      have hval : (-Complex.I - Complex.I) / Complex.I = (-2 : ℂ) := by
        calc
          (-Complex.I - Complex.I) / Complex.I = (-2 : ℂ) * Complex.I / Complex.I := by ring
          _ = -2 := mul_div_cancel_right₀ (-2 : ℂ) Complex.I_ne_zero
      rw [hval] at hdiag
      have htot := hdiag.add hoff
      rw [add_zero] at htot
      refine htot.congr fun γ ↦ ?_
      simp only [korepinSlavnovU_apply, ↓reduceIte, c, j₀, k₀, last₀, Complex.ofReal_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero]
      refine hoff.congr fun γ ↦ ?_
      simp only [korepinSlavnovU_apply, hjk, ↓reduceIte, zero_add, c, j₀, k₀, last₀,
        Complex.ofReal_mul]
      ring
  have hdet :
      Tendsto (fun γ : ℝ ↦ ((γ : ℂ) • korepinSlavnovU mu lam γ).det)
        atTop (𝓝 ((-2 : ℂ) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ)).det) :=
    Continuous.matrix_det continuous_id |>.continuousAt.tendsto.comp hentry
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  refine hdet.congr fun γ ↦ ?_
  rw [Matrix.det_smul, Fintype.card_fin]

/-- Strong-coupling asymptotic
$\gamma^{2(N-1)} (\det \mathcal{U}(\boldsymbol{\mu}, \boldsymbol{\lambda}))^2 \to 2^{2(N-1)}$
as $\gamma \to \infty$. -/
theorem tendsto_korepinSlavnovU_det_sq {N : ℕ} (mu : Fin (N - 1) → ℝ)
    (lam : Fin N → ℝ) (hlam : Function.Injective lam) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) ^ (2 * (N - 1)) * (korepinSlavnovU mu lam γ).det ^ 2)
      atTop (𝓝 ((2 : ℂ) ^ (2 * (N - 1)))) := by
  have _ := hlam
  have hsq :
      Tendsto (fun γ : ℝ ↦ ((γ : ℂ) ^ (N - 1) * (korepinSlavnovU mu lam γ).det) ^ 2)
        atTop (𝓝 (((-2 : ℂ) ^ (N - 1)) ^ 2)) :=
    (tendsto_korepinSlavnovU_det_scaled mu lam).pow 2
  have hlim : ((-2 : ℂ) ^ (N - 1)) ^ 2 = (2 : ℂ) ^ (2 * (N - 1)) := by
    rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]
    have h4 : ((-2 : ℂ) ^ 2) = (2 : ℂ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, mul_comm 2 (N - 1)]
  rw [hlim] at hsq
  refine hsq.congr fun γ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm (N - 1) 2]

/-- Strong-coupling asymptotic $\det \mathbb{M}(\boldsymbol{\lambda}) \to L^N$
as $\gamma \to \infty$. -/
theorem tendsto_gaudinMatrix_det {N : ℕ} (lam : Fin N → ℝ) (L : ℝ) :
    Tendsto (fun γ : ℝ ↦ (gaudinMatrix lam L γ).det) atTop (𝓝 (L ^ N)) := by
  have hentry :
      Tendsto (fun γ : ℝ ↦ gaudinMatrix lam L γ)
        atTop (𝓝 (L • (1 : Matrix (Fin N) (Fin N) ℝ))) := by
    refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      have hsum :
          Tendsto (fun γ : ℝ ↦ ∑ l : Fin N, scatteringKernel γ (lam j - lam l))
            atTop (𝓝 (∑ _l : Fin N, (0 : ℝ))) :=
        tendsto_finset_sum Finset.univ fun l _ ↦ tendsto_scatteringKernel_atTop (lam j - lam l)
      rw [Finset.sum_const_zero] at hsum
      have htot := (tendsto_const_nhds (x := L) |>.add hsum).sub (tendsto_scatteringKernel_atTop 0)
      simpa [gaudinMatrix_apply] using htot
    · have htot :=
        tendsto_const_nhds (x := (0 : ℝ)) |>.sub (tendsto_scatteringKernel_atTop (lam j - lam k))
      simpa [gaudinMatrix_apply, hjk] using htot
  have hdet :
      Tendsto (fun γ : ℝ ↦ (gaudinMatrix lam L γ).det)
        atTop (𝓝 (L • (1 : Matrix (Fin N) (Fin N) ℝ)).det) :=
    Continuous.matrix_det continuous_id |>.continuousAt.tendsto.comp hentry
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  exact hdet

private lemma two_mul_sum_card_Iio (N : ℕ) :
    2 * (∑ j : Fin N, (Finset.Iio j).card) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcard_cast : ∀ j : Fin n, (Finset.Iio j.castSucc).card = (Finset.Iio j).card := by
      intro j
      simp
    have hcard_last : (Finset.Iio (Fin.last n)).card = n := by
      simp
    simp only [hcard_cast, hcard_last]
    calc
      2 * ((∑ j : Fin n, (Finset.Iio j).card) + n)
          = 2 * (∑ j : Fin n, (Finset.Iio j).card) + 2 * n := by ring
      _ = n * (n - 1) + 2 * n := by rw [ih]
      _ = (n + 1) * (n + 1 - 1) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring

/-- Strong-coupling asymptotic $\|\boldsymbol{\lambda}\|^2 / \gamma^{N^2} \to
L^N \prod_{j > k} (\lambda_j - \lambda_k)^{-2}$ as $\gamma \to \infty$. -/
theorem tendsto_gaudinNormSq_div_pow {N : ℕ} (lam : Fin N → ℝ)
    (hlam : Function.Injective lam) (L : ℝ) :
    Tendsto (fun γ : ℝ ↦ gaudinNormSq lam L γ / γ ^ (N ^ 2)) atTop
      (𝓝 (L ^ N * ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ))) := by
  have hprod :
      Tendsto
        (fun γ : ℝ ↦
          ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
            (((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2)
        atTop
        (𝓝 (∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ))) := by
    refine tendsto_finset_prod Finset.univ fun j _ ↦
      tendsto_finset_prod (Finset.Iio j) fun k _ ↦ ?_
    have hnum : Tendsto (fun γ : ℝ ↦ ((lam j - lam k) / γ) ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
      ((tendsto_const_div_atTop (lam j - lam k)).pow 2).add tendsto_const_nhds
    rw [zero_pow (by decide), zero_add] at hnum
    have hdiv := hnum.div_const ((lam j - lam k) ^ 2)
    have hval : (1 : ℝ) / (lam j - lam k) ^ 2 = (lam j - lam k) ^ (-2 : ℤ) := by
      rw [zpow_neg, one_div]
      norm_cast
    rwa [hval] at hdiv
  have hlim :
      Tendsto
        (fun γ : ℝ ↦
          (∏ j : Fin N, ∏ k ∈ Finset.Iio j,
            (((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2) *
            (gaudinMatrix lam L γ).det)
        atTop
        (𝓝 ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ)) * L ^ N)) :=
    hprod.mul (tendsto_gaudinMatrix_det lam L)
  rw [mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hpow_exp : N + 2 * (∑ j : Fin N, (Finset.Iio j).card) = N ^ 2 := by
    rw [two_mul_sum_card_Iio, sq]
    cases N with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hprod_eq :
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) / (lam j - lam k) ^ 2) =
        γ ^ (2 * ∑ j : Fin N, (Finset.Iio j).card) *
          ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
            (((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2 := by
    calc
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) / (lam j - lam k) ^ 2)
          = ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
              (γ ^ 2 * ((((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2)) := by
            refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
            have hjk : lam j - lam k ≠ 0 := sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne')
            field_simp [hγ0, hjk]
      _ = (∏ j : Fin N, γ ^ (2 * (Finset.Iio j).card)) *
            ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
              (((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
      _ = γ ^ (2 * ∑ j : Fin N, (Finset.Iio j).card) *
            ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
              (((lam j - lam k) / γ) ^ 2 + 1) / (lam j - lam k) ^ 2 := by
          have hpow_prod :
              (∏ j : Fin N, γ ^ (2 * (Finset.Iio j).card)) =
                γ ^ (2 * ∑ j : Fin N, (Finset.Iio j).card) := by
            have h1 :
                (∏ j : Fin N, γ ^ (2 * (Finset.Iio j).card)) =
                  ∏ j : Fin N, (γ ^ 2) ^ (Finset.Iio j).card :=
              Finset.prod_congr rfl fun j _ ↦ pow_mul γ 2 (Finset.Iio j).card
            rw [h1, Finset.prod_pow_eq_pow_sum, ← pow_mul]
          rw [hpow_prod]
  have hγ_pow : γ ^ N * γ ^ (2 * ∑ j : Fin N, (Finset.Iio j).card) = γ ^ (N ^ 2) := by
    rw [← pow_add, hpow_exp]
  simp only [gaudinNormSq_def]
  rw [hprod_eq, ← mul_assoc, hγ_pow, mul_comm (γ ^ (N ^ 2)), mul_assoc _ (γ ^ (N ^ 2)),
    mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero (N ^ 2) hγ0)]

/-- Concrete `N = 1`, `L = 1` counterexample to the literal prefactor `(2 / L)^(2N - 1)` in
`main.tex:307` (`arXiv:2410.20929v4`, formerly Eq. (304)): for all `γ > 0`,
`liebLinigerFormFactorSq ![ ] ![0] 1 γ = 1`, whereas
`tonksGirardeauFormFactorSqPaper ![ ] ![0] 1 = 2`. -/
theorem eq304_counterexample :
    let lam : Fin 1 → ℝ := ![0]
    let mu : Fin 0 → ℝ := ![]
    Function.Injective lam ∧ Function.Injective mu ∧ (∀ j k, lam j ≠ mu k) ∧
      (∀ γ > 0, liebLinigerFormFactorSq mu lam 1 γ = 1) ∧
      tonksGirardeauFormFactorSqPaper mu lam 1 = 2 ∧
      ¬ Tendsto (fun γ ↦ liebLinigerFormFactorSq mu lam 1 γ) atTop
        (𝓝 (tonksGirardeauFormFactorSqPaper mu lam 1)) := by
  intro lam mu
  have h0 : Finset.Iio (0 : Fin 1) = ∅ := by
    ext x
    simp [Fin.eq_zero x]
  have heval : ∀ γ > 0, liebLinigerFormFactorSq mu lam 1 γ = 1 := by
    intro γ hγ
    have hγ0 : γ ≠ 0 := hγ.ne'
    simp [Matrix.det_fin_zero, h0, hγ0]
  have hpaper : tonksGirardeauFormFactorSqPaper mu lam 1 = 2 := by
    simp [h0]
  refine ⟨?_, ?_, ?_, heval, hpaper, ?_⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro a
    exact Fin.elim0 a
  · intro _ k
    exact Fin.elim0 k
  · intro ht
    rw [hpaper] at ht
    have ht1 : Tendsto (fun γ : ℝ ↦ liebLinigerFormFactorSq mu lam 1 γ) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact (heval γ hγ).symm
    have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique ht1 ht
    norm_num at h12

/-- Strict positivity of the Tonks–Girardeau form factor `tonksGirardeauFormFactorSq` when `0 < L`,
both rapidity sets are injective, and `lam` and `mu` are disjoint. -/
theorem tonksGirardeauFormFactorSq_pos {N : ℕ} (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ)
    {L : ℝ} (hL : 0 < L) (hlam : Function.Injective lam) (hmu : Function.Injective mu)
    (hdisj : ∀ j k, lam j ≠ mu k) :
    0 < tonksGirardeauFormFactorSq mu lam L := by
  rw [tonksGirardeauFormFactorSq_def]
  have h1 : 0 < (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) := by positivity
  have h2 : 0 < ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2 :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne'))
  have h3 : 0 < ∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2 :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hmu.ne (Finset.mem_Iio.mp hk).ne'))
  have h4 : 0 < ∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2 :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hdisj j k))
  exact mul_pos h1 (div_pos (mul_pos h2 h3) h4)

/-- Strong-coupling ($\gamma \to \infty$) limit of the Lieb–Liniger one-body form factor:
as $\gamma \to \infty$, $|\langle \boldsymbol{\mu} | \Psi(0) | \boldsymbol{\lambda} \rangle|^2$
converges to the Tonks–Girardeau form factor `tonksGirardeauFormFactorSq mu lam L`.
When `lam` and `mu` are disjoint and `0 < L`, the limit is strictly positive by
`tonksGirardeauFormFactorSq_pos`. -/
theorem tendsto_liebLinigerFormFactorSq_strongCoupling {N : ℕ} (hN : 1 ≤ N)
    (mu : Fin (N - 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) (hL : L ≠ 0)
    (hlam : Function.Injective lam) (hmu : Function.Injective mu)
    (hdisj : ∀ j k, lam j ≠ mu k) :
    Tendsto (fun γ : ℝ ↦ liebLinigerFormFactorSq mu lam L γ) atTop
      (𝓝 (tonksGirardeauFormFactorSq mu lam L)) := by
  have _ := hdisj
  have hprod_lam :
      Tendsto
        (fun γ : ℝ ↦
          ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (((lam j - lam k) / γ) ^ 2 + 1) ^ 2)
        atTop (𝓝 1) := by
    have h1 :
        Tendsto
          (fun γ : ℝ ↦
            ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (((lam j - lam k) / γ) ^ 2 + 1) ^ 2)
          atTop (𝓝 (∏ _j : Fin N, ∏ _k ∈ Finset.Iio _j, ((0 : ℝ) ^ 2 + 1) ^ 2)) :=
      tendsto_finset_prod Finset.univ fun j _ ↦
        tendsto_finset_prod (Finset.Iio j) fun k _ ↦
          (((tendsto_const_div_atTop (lam j - lam k)).pow 2).add tendsto_const_nhds).pow 2
    simpa using h1
  have hnormSq_cont : Continuous Complex.normSq := by
    change Continuous fun z : ℂ ↦ z.re * z.re + z.im * z.im
    exact (Complex.continuous_re.mul Complex.continuous_re).add
      (Complex.continuous_im.mul Complex.continuous_im)
  have hdetU_norm :
      Tendsto (fun γ : ℝ ↦ Complex.normSq ((γ : ℂ) ^ (N - 1) * (korepinSlavnovU mu lam γ).det))
        atTop (𝓝 ((2 : ℝ) ^ (2 * (N - 1)))) := by
    have h := hnormSq_cont.continuousAt.tendsto.comp (tendsto_korepinSlavnovU_det_scaled mu lam)
    have hval : Complex.normSq ((-2 : ℂ) ^ (N - 1)) = (2 : ℝ) ^ (2 * (N - 1)) := by
      have hre : ((-2 : ℂ) ^ (N - 1)) = ((((-2 : ℝ) ^ (N - 1)) : ℝ) : ℂ) := by norm_cast
      rw [hre, Complex.normSq_ofReal, ← sq, ← pow_mul, mul_comm (N - 1) 2, pow_mul]
      have h4 : ((-2 : ℝ) ^ 2) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul, mul_comm 2 (N - 1)]
    rwa [hval] at h
  have hnorm_mu := tendsto_gaudinNormSq_div_pow mu hmu L
  have hnorm_lam := tendsto_gaudinNormSq_div_pow lam hlam L
  have hden_lim_ne :
      (L ^ (N - 1) * ∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ (-2 : ℤ)) *
        (L ^ N * ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · refine mul_ne_zero (pow_ne_zero _ hL) ?_
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hmu.ne (Finset.mem_Iio.mp hk).ne'))
    · refine mul_ne_zero (pow_ne_zero _ hL) ?_
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne'))
  let C : ℝ := 1 / (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2)
  have hquot :=
    (tendsto_const_nhds (x := C) |>.mul (hprod_lam.mul hdetU_norm)).div
      (hnorm_mu.mul hnorm_lam) hden_lim_ne
  have htarget :
      C * (1 * (2 : ℝ) ^ (2 * (N - 1))) /
        ((L ^ (N - 1) * ∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ (-2 : ℤ)) *
          (L ^ N * ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ))) =
        tonksGirardeauFormFactorSq mu lam L := by
    have hLpow : L ^ (N - 1) * L ^ N = L ^ (2 * N - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hinv_lam :
        (∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ (-2 : ℤ))⁻¹ =
          ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2 := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zpow_neg, inv_inv]
      norm_cast
    have hinv_mu :
        (∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ (-2 : ℤ))⁻¹ =
          ∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2 := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zpow_neg, inv_inv]
      norm_cast
    simp only [C, tonksGirardeauFormFactorSq_def]
    rw [mul_mul_mul_comm, hLpow, one_mul, div_eq_mul_inv, mul_inv, mul_inv, hinv_mu, hinv_lam]
    ring
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hnorm_mu.eventually_ne (by
    refine mul_ne_zero (pow_ne_zero _ hL) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hmu.ne (Finset.mem_Iio.mp hk).ne'))),
    hnorm_lam.eventually_ne (by
    refine mul_ne_zero (pow_ne_zero _ hL) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne')))] with
    γ hγ hmu_ne hlam_ne
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hgaudin_mu_ne : gaudinNormSq mu L γ ≠ 0 :=
    fun h0 ↦ hmu_ne (by rw [h0, zero_div])
  have hgaudin_lam_ne : gaudinNormSq lam L γ ≠ 0 :=
    fun h0 ↦ hlam_ne (by rw [h0, zero_div])
  have hprod_lam_eq :
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) ^ 2) =
        γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card) *
          ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (((lam j - lam k) / γ) ^ 2 + 1) ^ 2 := by
    calc
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ((lam j - lam k) ^ 2 + γ ^ 2) ^ 2)
          = ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
              (γ ^ 4 * (((lam j - lam k) / γ) ^ 2 + 1) ^ 2) := by
            refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
            field_simp [hγ0]
      _ = (∏ j : Fin N, γ ^ (4 * (Finset.Iio j).card)) *
            ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (((lam j - lam k) / γ) ^ 2 + 1) ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
      _ = γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card) *
            ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (((lam j - lam k) / γ) ^ 2 + 1) ^ 2 := by
          have hpow_prod :
              (∏ j : Fin N, γ ^ (4 * (Finset.Iio j).card)) =
                γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card) := by
            have h1 :
                (∏ j : Fin N, γ ^ (4 * (Finset.Iio j).card)) =
                  ∏ j : Fin N, (γ ^ 4) ^ (Finset.Iio j).card :=
              Finset.prod_congr rfl fun j _ ↦ pow_mul γ 4 (Finset.Iio j).card
            rw [h1, Finset.prod_pow_eq_pow_sum, ← pow_mul]
          rw [hpow_prod]
  have hnormSq_det :
      Complex.normSq ((γ : ℂ) ^ (N - 1) * (korepinSlavnovU mu lam γ).det) =
        γ ^ (2 * (N - 1)) * Complex.normSq (korepinSlavnovU mu lam γ).det := by
    rw [map_mul, map_pow, Complex.normSq_ofReal, ← sq, ← pow_mul]
  have hexp_eq :
      2 * (N - 1) + ((N - 1) ^ 2 + N ^ 2) =
        (2 * N - 1) + 4 * (∑ j : Fin N, (Finset.Iio j).card) := by
    have hsum2 : 4 * (∑ j : Fin N, (Finset.Iio j).card) = 2 * (N * (N - 1)) := by
      calc
        4 * (∑ j : Fin N, (Finset.Iio j).card)
            = 2 * (2 * (∑ j : Fin N, (Finset.Iio j).card)) := by ring
        _ = 2 * (N * (N - 1)) := by rw [two_mul_sum_card_Iio]
    rw [hsum2]
    cases N with
    | zero => omega
    | succ m =>
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp only [Nat.add_sub_cancel, hsub]
      ring
  have hγ_cancel :
      γ ^ (2 * (N - 1)) * (γ ^ ((N - 1) ^ 2) * γ ^ (N ^ 2)) =
        γ ^ (2 * N - 1) * γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card) := by
    rw [← pow_add, ← pow_add, ← pow_add, hexp_eq]
  dsimp only [Pi.div_apply, C]
  simp only [liebLinigerFormFactorSq_def]
  rw [hprod_lam_eq, hnormSq_det]
  have h1 : γ ^ ((N - 1) ^ 2) ≠ 0 := pow_ne_zero _ hγ0
  have h2 : γ ^ (N ^ 2) ≠ 0 := pow_ne_zero _ hγ0
  field_simp [h1, h2, hgaudin_mu_ne, hgaudin_lam_ne]
  congr 1
  calc
    γ ^ (2 * (N - 1)) * Complex.normSq (korepinSlavnovU mu lam γ).det *
        γ ^ ((N - 1) ^ 2) * γ ^ (N ^ 2)
        = (γ ^ (2 * (N - 1)) * (γ ^ ((N - 1) ^ 2) * γ ^ (N ^ 2))) *
            Complex.normSq (korepinSlavnovU mu lam γ).det := by ring
    _ = (γ ^ (2 * N - 1) * γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card)) *
          Complex.normSq (korepinSlavnovU mu lam γ).det := by rw [hγ_cancel]
    _ = Complex.normSq (korepinSlavnovU mu lam γ).det * γ ^ (2 * N - 1) *
          γ ^ (4 * ∑ j : Fin N, (Finset.Iio j).card) := by ring

end Papers.arxiv_2410_20929

end
