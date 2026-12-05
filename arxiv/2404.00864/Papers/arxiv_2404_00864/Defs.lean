module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MultivariateT.Moments

/-!
# Core Definitions for Convolution-$t$ Distributions

This module defines the unified Student-$t$/Gaussian probability laws, cluster block selection
operators, base independent cluster laws, and multivariate convolution-$t$ laws and densities from
Hansen and Tong (2024, Sections 2 and 3.2).

## Main declarations

* `tOrGaussianMeasure`, `tOrGaussianPDFReal`: unified $t_{n,\nu}(\mu, \Sigma)$ and Gaussian
  ($\nu = \infty$) laws and real densities via `WithTop ℝ`.
* `map_affine_tOrGaussianMeasure`: affine closure $Y = B X \sim t_{m,\nu}(B\mu, B\Sigma B')$.
* `eBlock`, `JBlock`, `colBlock`, `subBlock`, `sigmaPackCLE`: cluster block selection matrices
  ($I_n = \sum_k J_k$) and packing equivalence on `EuclideanSpace ℝ ((k : κ) × ι k)`.
* `convTBaseMeasure`, `convTBasePDFReal`: independent component base law
  $X = (X_1', \ldots, X_K')'$ and product density.
* `convTMeasure`, `convTPDFReal`: multivariate convolution-$t$ distribution
  $\mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}(\mu, \Xi)$ and its invertible-$\Xi$ density.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder BigOperators

namespace Papers.arxiv_2404_00864

/-! ### 1. Unified Student-$t$ and Gaussian Distributions (`WithTop ℝ`) -/

section TOrGaussian

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Unified multivariate $t$ or Gaussian probability measure $t_{n,\nu}(m, S)$ for
`ν : WithTop ℝ`, returning `multivariateGaussian m S` at `ν = ⊤` (`∞`) when `S.PosSemidef`,
`multivariateTMeasure m S r` at finite `ν = (r : ℝ)`, and `0` outside the valid range. -/
def tOrGaussianMeasure (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (ν : WithTop ℝ) :
    Measure (EuclideanSpace ℝ α) := by
  classical
  exact match ν with
  | ⊤ => if S.PosSemidef then multivariateGaussian m S else 0
  | (r : ℝ) => TauCeti.Probability.multivariateTMeasure m S r

@[simp]
theorem tOrGaussianMeasure_top_of_posSemidef (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    (hS : S.PosSemidef) :
    tOrGaussianMeasure m S ⊤ = multivariateGaussian m S := by
  classical
  simp [tOrGaussianMeasure, hS]

@[simp]
theorem tOrGaussianMeasure_coe (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (r : ℝ) :
    tOrGaussianMeasure m S (r : WithTop ℝ) = TauCeti.Probability.multivariateTMeasure m S r :=
  by rfl

@[simp]
theorem tOrGaussianMeasure_of_not_posSemidef (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    (hS : ¬ S.PosSemidef) (ν : WithTop ℝ) :
    tOrGaussianMeasure m S ν = 0 := by
  classical
  cases ν with
  | top => simp [tOrGaussianMeasure, hS]
  | coe r => simp [tOrGaussianMeasure, hS]

@[simp]
theorem tOrGaussianMeasure_of_nonpos (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ)
    {ν : WithTop ℝ} (hν : ν ≤ 0) :
    tOrGaussianMeasure m S ν = 0 := by
  cases ν with
  | top => exact absurd hν (not_le_of_gt (WithTop.coe_lt_top (0 : ℝ)))
  | coe r =>
    have hr : r ≤ 0 := WithTop.coe_le_coe.mp hν
    simp [tOrGaussianMeasure, hr]

theorem isProbabilityMeasure_tOrGaussianMeasure (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    {ν : WithTop ℝ} (hν : 0 < ν) (hS : S.PosSemidef) :
    IsProbabilityMeasure (tOrGaussianMeasure m S ν) := by
  cases ν with
  | top =>
    rw [tOrGaussianMeasure_top_of_posSemidef m hS]
    infer_instance
  | coe r =>
    rw [tOrGaussianMeasure_coe]
    have hr : 0 < r := WithTop.coe_pos.mp hν
    exact TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure m hr hS

/-- Affine transformation law (`(eq:Y=00003DBX)`): `Y = L X + c` transforms
`tOrGaussianMeasure m S ν` into `tOrGaussianMeasure (L m + c) (L S Lᵀ) ν` for any `S.PosSemidef`
and `ν : WithTop ℝ`. -/
@[simp]
theorem map_affine_tOrGaussianMeasure (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    (hS : S.PosSemidef) (ν : WithTop ℝ) (L : Matrix β α ℝ) (c : EuclideanSpace ℝ β) :
    (tOrGaussianMeasure m S ν).map (fun x => L.toEuclideanLin x + c) =
      tOrGaussianMeasure (L.toEuclideanLin m + c) (L * S * Lᵀ) ν := by
  have hLS : (L * S * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L
  cases ν with
  | top =>
    rw [tOrGaussianMeasure_top_of_posSemidef m hS,
      tOrGaussianMeasure_top_of_posSemidef _ hLS,
      TauCeti.Probability.map_affine_multivariateGaussian m hS L c]
  | coe r =>
    rw [tOrGaussianMeasure_coe, tOrGaussianMeasure_coe,
      TauCeti.Probability.map_affine_multivariateTMeasure m hS r L c]

/-- Real-valued density of `tOrGaussianMeasure m S ν`, combining `multivariateTPDFReal` and
`multivariateGaussianPDFReal` (`(eq:t-density)` and `(eq:N-density)`). -/
def tOrGaussianPDFReal (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (ν : WithTop ℝ)
    (x : EuclideanSpace ℝ α) : ℝ := by
  classical
  exact match ν with
  | ⊤ => if S.PosDef then TauCeti.Probability.multivariateGaussianPDFReal m S x else 0
  | (r : ℝ) => TauCeti.Probability.multivariateTPDFReal m S r x

@[simp]
theorem tOrGaussianPDFReal_top_of_posDef (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ α) :
    tOrGaussianPDFReal m S ⊤ x = TauCeti.Probability.multivariateGaussianPDFReal m S x := by
  classical
  simp [tOrGaussianPDFReal, hS]

@[simp]
theorem tOrGaussianPDFReal_coe (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ α) :
    tOrGaussianPDFReal m S (r : WithTop ℝ) x =
      TauCeti.Probability.multivariateTPDFReal m S r x := by
  rfl

theorem tOrGaussianPDFReal_nonneg (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (ν : WithTop ℝ)
    (x : EuclideanSpace ℝ α) : 0 ≤ tOrGaussianPDFReal m S ν x := by
  classical
  cases ν with
  | top =>
    by_cases hS : S.PosDef
    · rw [tOrGaussianPDFReal_top_of_posDef m hS]
      exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x
    · simp [tOrGaussianPDFReal, hS]
  | coe r => exact TauCeti.Probability.multivariateTPDFReal_nonneg m S r x

theorem tOrGaussianPDFReal_pos (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosDef)
    {ν : WithTop ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ α) :
    0 < tOrGaussianPDFReal m S ν x := by
  cases ν with
  | top =>
    rw [tOrGaussianPDFReal_top_of_posDef m hS]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m x
  | coe r =>
    exact TauCeti.Probability.multivariateTPDFReal_pos m (WithTop.coe_pos.mp hν) hS x

@[fun_prop]
theorem measurable_tOrGaussianPDFReal (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ)
    (ν : WithTop ℝ) : Measurable (tOrGaussianPDFReal m S ν) := by
  classical
  cases ν with
  | top =>
    by_cases hS : S.PosDef
    · have htop : tOrGaussianPDFReal m S ⊤ =
          TauCeti.Probability.multivariateGaussianPDFReal m S :=
        funext (tOrGaussianPDFReal_top_of_posDef m hS)
      rw [htop]
      exact TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
    · have hzero : tOrGaussianPDFReal m S ⊤ = fun _ => 0 :=
        funext fun x => by simp [tOrGaussianPDFReal, hS]
      rw [hzero]
      exact measurable_const
  | coe r => exact TauCeti.Probability.measurable_multivariateTPDFReal m S r

theorem tOrGaussianMeasure_eq_withDensity (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ}
    (hS : S.PosDef) {ν : WithTop ℝ} (hν : 0 < ν) :
    tOrGaussianMeasure m S ν =
      volume.withDensity fun x => ENNReal.ofReal (tOrGaussianPDFReal m S ν x) := by
  cases ν with
  | top =>
    rw [tOrGaussianMeasure_top_of_posSemidef m hS.posSemidef,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
    congr 1
    funext x
    rw [tOrGaussianPDFReal_top_of_posDef m hS x,
      ← congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S) x]
  | coe r =>
    rw [tOrGaussianMeasure_coe,
      TauCeti.Probability.multivariateTMeasure_eq_withDensity m (WithTop.coe_pos.mp hν) hS]
    congr 1
    funext x
    rw [tOrGaussianPDFReal_coe, ← TauCeti.Probability.multivariateTPDF_eq_ofReal m S r x]

end TOrGaussian

/-! ### 2. Cluster Block Selectors & Packing Isomorphism -/

section BlockStructure

variable {κ : Type*} {ι : κ → Type*}

/-- The $n \times n_k$ column selection matrix $e_k$ selecting cluster `k` in `(j : κ) × ι j`,
with `I_n = (e_1, \dots, e_K)`. -/
def eBlock [DecidableEq κ] [∀ k, DecidableEq (ι k)] (k : κ) :
    Matrix ((j : κ) × ι j) (ι k) ℝ :=
  fun p i => if p = ⟨k, i⟩ then 1 else 0

@[simp]
theorem eBlock_apply [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    (k : κ) (p : (j : κ) × ι j) (i : ι k) :
    eBlock (ι := ι) k p i = if p = ⟨k, i⟩ then 1 else 0 := by
  rfl

/-- The $n \times n$ block projection matrix $J_k = e_k e_k'$ for cluster `k`. -/
def JBlock [DecidableEq κ] [∀ k, DecidableEq (ι k)] [∀ k, Fintype (ι k)] (k : κ) :
    Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ :=
  eBlock k * (eBlock k)ᵀ

theorem JBlock_apply [DecidableEq κ] [∀ k, DecidableEq (ι k)] [∀ k, Fintype (ι k)]
    (k : κ) (p q : (j : κ) × ι j) :
    JBlock (ι := ι) k p q = if p = q ∧ p.1 = k then 1 else 0 := by
  simp only [JBlock, Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply]
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  by_cases hk₁ : j₁ = k
  · subst j₁
    by_cases hk₂ : j₂ = k
    · subst j₂
      by_cases hi : i₁ = i₂
      · subst i₁
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro a _ ha
          have hne : (⟨k, i₂⟩ : (j : κ) × ι j) ≠ ⟨k, a⟩ :=
            fun h => ha (eq_of_heq (Sigma.mk.inj h).2).symm
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · have hne : (⟨k, i₁⟩ : (j : κ) × ι j) ≠ ⟨k, i₂⟩ :=
          fun h => hi (eq_of_heq (Sigma.mk.inj h).2)
        simp only [hne, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h1 h2
        · exfalso
          exact hne (h1.trans h2.symm)
        · ring
        · ring
        · ring
    · have hne' : (⟨k, i₁⟩ : (j : κ) × ι j) ≠ ⟨j₂, i₂⟩ :=
        fun h => hk₂ (congrArg Sigma.fst h).symm
      simp only [hne', false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨j₂, i₂⟩ : (j : κ) × ι j) ≠ ⟨k, i⟩ := fun h => hk₂ (congrArg Sigma.fst h)
      simp [hne]
  · simp only [hk₁, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (⟨j₁, i₁⟩ : (j : κ) × ι j) ≠ ⟨k, i⟩ := fun h => hk₁ (congrArg Sigma.fst h)
    simp [hne]

@[simp]
theorem transpose_eBlock_mul_self [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι k)] (k : κ) :
    (eBlock (ι := ι) k)ᵀ * eBlock (ι := ι) k = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, Matrix.one_apply]
  by_cases h : i = i'
  · subst i
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (⟨k, i'⟩ : (j : κ) × ι j)]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exfalso
      have h12 : (⟨k, i⟩ : (j : κ) × ι j) = ⟨k, i'⟩ := h1.symm.trans h2
      exact h (eq_of_heq (Sigma.mk.inj h12).2)
    · ring
    · ring
    · ring

theorem transpose_eBlock_mul_ne [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι k)] {k l : κ} (hkl : k ≠ l) :
    (eBlock (ι := ι) k)ᵀ * eBlock (ι := ι) l = 0 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with h1 h2
  · exact False.elim (hkl (congrArg Sigma.fst (h1.symm.trans h2)))
  · ring
  · ring
  · ring

@[simp]
theorem sum_JBlock [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] :
    ∑ k : κ, JBlock (ι := ι) k = 1 := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.sum_apply, JBlock_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst j₁
    by_cases hi : i₁ = i₂
    · subst i₁
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j₂]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hne : (⟨j₂, i₁⟩ : (j : κ) × ι j) ≠ ⟨j₂, i₂⟩ :=
        fun h => hi (eq_of_heq (Sigma.mk.inj h).2)
      simp [hne]
  · have hne : (⟨j₁, i₁⟩ : (j : κ) × ι j) ≠ ⟨j₂, i₂⟩ := fun h => hj (congrArg Sigma.fst h)
    simp [hne]

@[simp]
theorem JBlock_transpose [DecidableEq κ] [∀ k, DecidableEq (ι k)] [∀ k, Fintype (ι k)] (k : κ) :
    (JBlock (ι := ι) k)ᵀ = JBlock (ι := ι) k := by
  simp [JBlock, Matrix.transpose_mul]

@[simp]
theorem JBlock_mul_self [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι k)] (k : κ) :
    JBlock (ι := ι) k * JBlock (ι := ι) k = JBlock (ι := ι) k := by
  calc
    (eBlock (ι := ι) k * (eBlock (ι := ι) k)ᵀ) * (eBlock k * (eBlock k)ᵀ) =
        eBlock k * ((eBlock k)ᵀ * eBlock k) * (eBlock k)ᵀ := by simp only [Matrix.mul_assoc]
    _ = eBlock k * (eBlock k)ᵀ := by rw [transpose_eBlock_mul_self, Matrix.mul_one]

theorem JBlock_mul_ne [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι k)] {k l : κ} (hkl : k ≠ l) :
    JBlock (ι := ι) k * JBlock (ι := ι) l = 0 := by
  calc
    (eBlock (ι := ι) k * (eBlock (ι := ι) k)ᵀ) * (eBlock l * (eBlock l)ᵀ) =
        eBlock k * ((eBlock k)ᵀ * eBlock l) * (eBlock l)ᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [transpose_eBlock_mul_ne hkl, Matrix.mul_zero, Matrix.zero_mul]

theorem posSemidef_JBlock [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι k)] [Finite κ] (k : κ) :
    (JBlock (ι := ι) k).PosSemidef := by
  have := Fintype.ofFinite κ
  have h := (Matrix.PosSemidef.one (n := ι k)).mul_mul_conjTranspose_same (eBlock (ι := ι) k)
  simpa only [JBlock, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using h

/-- The `k`-th column block $\Xi_k = \Xi e_k$ of a matrix with column cluster index
`(j : κ) × ι j`. -/
def colBlock [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {α : Type*} (Ξ : Matrix α ((j : κ) × ι j) ℝ) (k : κ) : Matrix α (ι k) ℝ :=
  Ξ * eBlock k

theorem colBlock_def [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {α : Type*} (Ξ : Matrix α ((j : κ) × ι j) ℝ) (k : κ) :
    colBlock Ξ k = Ξ * eBlock k := by
  rfl

@[simp]
theorem colBlock_apply [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {α : Type*} (Ξ : Matrix α ((j : κ) × ι j) ℝ) (k : κ) (a : α) (i : ι k) :
    colBlock Ξ k a i = Ξ a ⟨k, i⟩ := by
  simp only [colBlock, Matrix.mul_apply, eBlock_apply]
  rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The `(k, l)` subblock $\Xi_{kl} = e_k' \Xi e_l$ of a block-indexed square matrix. -/
def subBlock [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ) (k l : κ) : Matrix (ι k) (ι l) ℝ :=
  (eBlock k)ᵀ * Ξ * eBlock l

@[simp]
theorem subBlock_apply [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ) (k l : κ) (i : ι k) (j : ι l) :
    subBlock Ξ k l i j = Ξ ⟨k, i⟩ ⟨l, j⟩ := by
  simp only [subBlock, Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply]
  rw [Finset.sum_eq_single (⟨l, j⟩ : (j : κ) × ι j)]
  · rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem colBlock_mul_colBlock_transpose [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] {α : Type*} (Ξ : Matrix α ((j : κ) × ι j) ℝ) (k : κ) :
    colBlock Ξ k * (colBlock Ξ k)ᵀ = Ξ * JBlock k * Ξᵀ := by
  simp only [colBlock, JBlock, Matrix.transpose_mul, Matrix.mul_assoc]

theorem sum_colBlock_mul_transpose [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] {α : Type*} (Ξ : Matrix α ((j : κ) × ι j) ℝ) :
    ∑ k : κ, colBlock Ξ k * (colBlock Ξ k)ᵀ = Ξ * Ξᵀ := by
  simp only [colBlock_mul_colBlock_transpose, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_JBlock,
    Matrix.mul_one]

@[simp]
theorem toEuclideanLin_transpose_eBlock [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (k : κ) (x : EuclideanSpace ℝ ((j : κ) × ι j)) :
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin x = WithLp.toLp 2 (fun i : ι k => x ⟨k, i⟩) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, eBlock_apply,
    WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

@[simp]
theorem toEuclideanLin_eBlock_apply [DecidableEq κ] [∀ k, DecidableEq (ι k)]
    (k : κ) [Fintype (ι k)] (y : EuclideanSpace ℝ (ι k)) (p : (j : κ) × ι j) :
    (eBlock (ι := ι) k).toEuclideanLin y p = if h : p.1 = k then y (h ▸ p.2) else 0 := by
  rcases p with ⟨j, i⟩
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, eBlock_apply]
  by_cases h : j = k
  · subst j
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      have hne : (⟨k, i⟩ : (j : κ) × ι j) ≠ ⟨k, a⟩ :=
        fun h0 => ha (eq_of_heq (Sigma.mk.inj h0).2).symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hne : ∀ a : ι k, (⟨j, i⟩ : (j : κ) × ι j) ≠ ⟨k, a⟩ :=
      fun a ha => h (congrArg Sigma.fst ha)
    simp [hne, h]

theorem det_blockDiagonal' [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (P : ∀ k : κ, Matrix (ι k) (ι k) ℝ) :
    (Matrix.blockDiagonal' P).det = ∏ k : κ, (P k).det := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hBT : (Matrix.blockDiagonal' P).BlockTriangular (fun p : (k : κ) × ι k => e p.1) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hlt
    exact Matrix.blockDiagonal'_apply_ne P i₁ i₂ fun h => (ne_of_lt hlt) (congrArg e h.symm)
  rw [hBT.det_fintype, ← e.prod_comp (fun a => ((Matrix.blockDiagonal' P).toSquareBlock _ a).det)]
  refine Finset.prod_congr rfl fun k _ => ?_
  let eqv : { p : (j : κ) × ι j // e p.1 = e k } ≃ ι k :=
    { toFun := fun ⟨⟨j, i⟩, hj⟩ => (e.injective hj) ▸ i
      invFun := fun i => ⟨⟨k, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, i⟩, hj⟩; cases e.injective hj; rfl
      right_inv := fun i => rfl }
  rw [← Matrix.det_reindex_self eqv.symm (P k)]
  congr 1
  ext ⟨⟨j₁, i₁⟩, h₁⟩ ⟨⟨j₂, i₂⟩, h₂⟩
  cases e.injective h₁
  cases e.injective h₂
  simp [Matrix.toSquareBlock_def, Matrix.reindex_apply, eqv]

/-- Continuous linear equivalence packing `(Π k : κ, EuclideanSpace ℝ (ι k))` into
`EuclideanSpace ℝ ((k : κ) × ι k)`. -/
def sigmaPackCLE [Fintype κ] [∀ k, Fintype (ι k)] :
    (Π k : κ, EuclideanSpace ℝ (ι k)) ≃L[ℝ] EuclideanSpace ℝ ((k : κ) × ι k) :=
  let lin : (Π k : κ, EuclideanSpace ℝ (ι k)) ≃ₗ[ℝ] EuclideanSpace ℝ ((k : κ) × ι k) :=
    { toFun := fun x => WithLp.toLp 2 fun p => x p.1 p.2
      invFun := fun y k => WithLp.toLp 2 fun i => y ⟨k, i⟩
      map_add' := fun x y => by ext ⟨k, i⟩; rfl
      map_smul' := fun c x => by ext ⟨k, i⟩; rfl
      left_inv := fun x => by ext k i; rfl
      right_inv := fun y => by ext ⟨k, i⟩; rfl }
  lin.toContinuousLinearEquiv

@[simp]
theorem sigmaPackCLE_apply [Fintype κ] [∀ k, Fintype (ι k)]
    (x : Π k : κ, EuclideanSpace ℝ (ι k)) (p : (j : κ) × ι j) :
    sigmaPackCLE x p = x p.1 p.2 := by
  rfl

@[simp]
theorem sigmaPackCLE_symm_apply [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (y : EuclideanSpace ℝ ((j : κ) × ι j)) (k : κ) :
    (sigmaPackCLE (ι := ι)).symm y k = (eBlock (ι := ι) k)ᵀ.toEuclideanLin y := by
  ext i
  simp [sigmaPackCLE]

theorem sum_eBlock_sigmaPackCLE_symm [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (y : EuclideanSpace ℝ ((j : κ) × ι j)) :
    ∑ k : κ, (eBlock (ι := ι) k).toEuclideanLin ((sigmaPackCLE (ι := ι)).symm y k) = y := by
  ext ⟨j, i⟩
  change (∑ k : κ, (eBlock (ι := ι) k).toEuclideanLin ((sigmaPackCLE (ι := ι)).symm y k)).ofLp
    ⟨j, i⟩ = y.ofLp ⟨j, i⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ k : κ, (eBlock (ι := ι) k).toEuclideanLin ((sigmaPackCLE (ι := ι)).symm y k) ⟨j, i⟩) =
    y ⟨j, i⟩
  simp_rw [toEuclideanLin_eBlock_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceDIte]
    rfl
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

theorem measurePreserving_sigmaPackCLE [Fintype κ] [∀ k, Fintype (ι k)] :
    MeasurePreserving (sigmaPackCLE (ι := ι))
      (Measure.pi fun k : κ => (volume : Measure (EuclideanSpace ℝ (ι k))))
      (volume : Measure (EuclideanSpace ℝ ((k : κ) × ι k))) := by
  let e₀ : (Π k : κ, ι k → ℝ) ≃ᵐ ((k : κ) × ι k → ℝ) :=
    { toFun := fun f (p : (k : κ) × ι k) => f p.1 p.2
      invFun := fun g k i => g ⟨k, i⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl
      measurable_toFun := Measurable.of_eval fun (p : (k : κ) × ι k) =>
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := Measurable.of_eval fun k =>
        Measurable.of_eval fun i => measurable_pi_apply (⟨k, i⟩ : (k : κ) × ι k) }
  have he₀ : MeasurePreserving e₀
      (Measure.pi fun k : κ => (volume : Measure (ι k → ℝ)))
      (volume : Measure ((k : κ) × ι k → ℝ)) := by
    refine ⟨e₀.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e₀.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e₀ ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun k : κ => Set.pi Set.univ (fun i : ι k => s ⟨k, i⟩)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall]
      rfl
    rw [hpre, Measure.pi_pi]
    change (∏ k : κ, (Measure.pi fun _ : ι k => (volume : Measure ℝ))
        (Set.pi Set.univ fun i : ι k => s ⟨k, i⟩)) =
      ∏ p : (k : κ) × ι k, (volume : Measure ℝ) (s p)
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : (k : κ) × ι k => (volume : Measure ℝ) (s p))).symm
  have hmap_vol (k : κ) :
      Measure.map (WithLp.toLp 2 : (ι k → ℝ) → EuclideanSpace ℝ (ι k)) volume = volume :=
    (PiLp.volume_preserving_toLp (ι k)).map_eq
  have hsig (k : κ) :
      SigmaFinite (Measure.map (WithLp.toLp 2 : (ι k → ℝ) → EuclideanSpace ℝ (ι k)) volume) := by
    rw [hmap_vol k]
    infer_instance
  have h1 : MeasurePreserving (fun f : Π k : κ, ι k → ℝ => fun k => WithLp.toLp 2 (f k))
      (Measure.pi fun k : κ => (volume : Measure (ι k → ℝ)))
      (Measure.pi fun k : κ => (volume : Measure (EuclideanSpace ℝ (ι k)))) := by
    refine ⟨Measurable.of_eval fun k =>
        (PiLp.volume_preserving_toLp (ι k)).measurable.comp (measurable_pi_apply k), ?_⟩
    rw [Measure.pi_map_pi fun k => (PiLp.volume_preserving_toLp (ι k)).measurable.aemeasurable]
    exact congrArg Measure.pi (funext hmap_vol)
  have h2 := (PiLp.volume_preserving_toLp ((k : κ) × ι k)).comp he₀
  have hcomp : ((sigmaPackCLE (ι := ι) : _ → _) ∘
      fun (f : Π k : κ, ι k → ℝ) k => WithLp.toLp 2 (f k)) =
      (WithLp.toLp 2 : ((k : κ) × ι k → ℝ) → EuclideanSpace ℝ ((k : κ) × ι k)) ∘ e₀ := by
    funext f
    ext ⟨k, i⟩
    rfl
  refine ⟨(sigmaPackCLE (ι := ι)).continuous.measurable, ?_⟩
  rw [← h1.map_eq, Measure.map_map (sigmaPackCLE (ι := ι)).continuous.measurable h1.measurable,
    hcomp, h2.map_eq]

end BlockStructure

/-! ### 3. Base Law and Multivariate Convolution-$t$ Distributions -/

section ConvolutionT

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Base distribution of independent components $X = (X_1', \dots, X_K')'$ with
$X_k \sim t_{n_k, \nu_k}(0, I_{n_k})$ (`⊤` for Gaussian $N(0, I_{n_k})$). -/
def convTBaseMeasure (ν : κ → WithTop ℝ) :
    Measure (EuclideanSpace ℝ ((k : κ) × ι k)) :=
  (Measure.pi fun k : κ =>
    tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)).map
      sigmaPackCLE

omit [DecidableEq κ] in
theorem convTBaseMeasure_def (ν : κ → WithTop ℝ) :
    convTBaseMeasure ι ν =
      (Measure.pi fun k : κ =>
        tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)).map
          sigmaPackCLE := by
  rfl

/-- Joint product density `f_X(x) = ∏ k, f_{X_k}(x_k)` (`(eq:fx1)`). -/
def convTBasePDFReal (ν : κ → WithTop ℝ) (x : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  ∏ k : κ, tOrGaussianPDFReal (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)
    ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)

theorem convTBasePDFReal_def (ν : κ → WithTop ℝ) (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTBasePDFReal ι ν x =
      ∏ k : κ, tOrGaussianPDFReal (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)
        ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) := by
  rfl

theorem convTBasePDFReal_nonneg (ν : κ → WithTop ℝ) (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    0 ≤ convTBasePDFReal ι ν x :=
  Finset.prod_nonneg fun k _ => tOrGaussianPDFReal_nonneg _ _ (ν k) _

theorem convTBasePDFReal_pos {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    0 < convTBasePDFReal ι ν x :=
  Finset.prod_pos fun k _ =>
    tOrGaussianPDFReal_pos _ Matrix.PosDef.one (hν k) _

@[fun_prop]
theorem measurable_convTBasePDFReal (ν : κ → WithTop ℝ) :
    Measurable (convTBasePDFReal ι ν) := by
  unfold convTBasePDFReal
  refine Finset.measurable_prod _ fun k _ => ?_
  exact (measurable_tOrGaussianPDFReal _ _ (ν k)).comp
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable

omit [DecidableEq κ] in
theorem isProbabilityMeasure_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    IsProbabilityMeasure (convTBaseMeasure ι ν) := by
  have hprob (k : κ) : IsProbabilityMeasure
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
    isProbabilityMeasure_tOrGaussianMeasure _ (hν k) Matrix.PosSemidef.one
  rw [convTBaseMeasure]
  infer_instance

theorem convTBaseMeasure_eq_withDensity {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    convTBaseMeasure ι ν =
      volume.withDensity fun x => ENNReal.ofReal (convTBasePDFReal ι ν x) := by
  have hprob (k : κ) : IsProbabilityMeasure
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
    isProbabilityMeasure_tOrGaussianMeasure _ (hν k) Matrix.PosSemidef.one
  have hfam (k : κ) : tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k) =
      (volume : Measure (EuclideanSpace ℝ (ι k))).withDensity
        fun x => ENNReal.ofReal (tOrGaussianPDFReal 0 1 (ν k) x) :=
    tOrGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one (hν k)
  have hprob' (k : κ) : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (ι k))).withDensity
        fun x => ENNReal.ofReal (tOrGaussianPDFReal 0 1 (ν k) x)) := by
    rw [← hfam k]
    exact hprob k
  have hfam_fun : (fun k : κ =>
      tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) =
      fun k : κ => (volume : Measure (EuclideanSpace ℝ (ι k))).withDensity
        fun x => ENNReal.ofReal (tOrGaussianPDFReal 0 1 (ν k) x) :=
    funext hfam
  have hmap : Measure.map (⇑(sigmaPackCLE (ι := ι)).toHomeomorph.toMeasurableEquiv)
      (Measure.pi fun k : κ => (volume : Measure (EuclideanSpace ℝ (ι k)))) = volume :=
    (measurePreserving_sigmaPackCLE (ι := ι)).map_eq
  rw [convTBaseMeasure, hfam_fun,
    TauCeti.pi_withDensity (fun k => (volume : Measure (EuclideanSpace ℝ (ι k))))
      fun k => (measurable_tOrGaussianPDFReal _ _ (ν k)).ennreal_ofReal,
    ← ContinuousLinearEquiv.coe_toHomeomorph (sigmaPackCLE (ι := ι)),
    ← Homeomorph.toMeasurableEquiv_coe (sigmaPackCLE (ι := ι)).toHomeomorph,
    MeasurableEquiv.map_withDensity, hmap]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Homeomorph.toMeasurableEquiv_symm_coe, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    sigmaPackCLE_symm_apply, convTBasePDFReal]
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ => tOrGaussianPDFReal_nonneg _ _ (ν k) _).symm

/-- Mutual independence of the cluster subvectors $X_k = e_k' X$ under `convTBaseMeasure`. -/
theorem iIndepFun_cluster_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    iIndepFun (fun k (x : EuclideanSpace ℝ ((j : κ) × ι j)) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) (convTBaseMeasure ι ν) := by
  have hprob (k : κ) : IsProbabilityMeasure
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
    isProbabilityMeasure_tOrGaussianMeasure _ (hν k) Matrix.PosSemidef.one
  have hpi : iIndepFun (fun k (z : Π j : κ, EuclideanSpace ℝ (ι j)) => z k)
      (Measure.pi fun k : κ => tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
    iIndepFun_pi fun k => aemeasurable_id
  have heq : (fun k (z : Π j : κ, EuclideanSpace ℝ (ι j)) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin (sigmaPackCLE (ι := ι) z)) = fun k z => z k := by
    funext k z
    ext i
    simp only [sigmaPackCLE, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, eBlock_apply]
    change (∑ x : (j : κ) × ι j, (if x = ⟨k, i⟩ then (1 : ℝ) else 0) * (z x.1).ofLp x.2) =
      (z k).ofLp i
    rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hm (k : κ) : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x :=
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmeas_inter : MeasurableSet
      (⋂ k ∈ s, (fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ⁻¹' sets k) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => (hm k) (hsets k hk)
  rw [convTBaseMeasure, Measure.map_apply (sigmaPackCLE (ι := ι)).continuous.measurable hmeas_inter]
  have hrhs : (∏ k ∈ s, (Measure.map (sigmaPackCLE (ι := ι))
      (Measure.pi fun k : κ => tOrGaussianMeasure 0 1 (ν k)))
      ((fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ⁻¹' sets k)) =
      ∏ k ∈ s, (Measure.pi fun k : κ => tOrGaussianMeasure 0 1 (ν k))
        ((fun z => z k) ⁻¹' sets k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Measure.map_apply (sigmaPackCLE (ι := ι)).continuous.measurable (hm k (hsets k hk)),
      Set.preimage_preimage]
    have hpre : (fun z => (eBlock (ι := ι) k)ᵀ.toEuclideanLin (sigmaPackCLE (ι := ι) z)) ⁻¹'
          sets k =
        (fun z : Π j : κ, EuclideanSpace ℝ (ι j) => z k) ⁻¹' sets k := by
      ext z
      exact (congrArg (· ∈ sets k) (congrFun (congrFun heq k) z)).to_iff
    rw [hpre]
  rw [hrhs]
  have hpre_iInter : sigmaPackCLE (ι := ι) ⁻¹'
      ⋂ k ∈ s, (fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ⁻¹' sets k =
      ⋂ k ∈ s, (fun z : Π j : κ, EuclideanSpace ℝ (ι j) => z k) ⁻¹' sets k := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iInter]
    refine forall₂_congr fun k _ => ?_
    exact (congrArg (· ∈ sets k) (congrFun (congrFun heq k) z)).to_iff
  rw [hpre_iInter]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi) s hsets

theorem map_cluster_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (k : κ) :
    (convTBaseMeasure ι ν).map (fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) =
      tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k) := by
  have hprob (j : κ) : IsProbabilityMeasure
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι j)) 1 (ν j)) :=
    isProbabilityMeasure_tOrGaussianMeasure _ (hν j) Matrix.PosSemidef.one
  have hm : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x :=
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [convTBaseMeasure, Measure.map_map hm (sigmaPackCLE (ι := ι)).continuous.measurable]
  have hcomp : ((fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ∘ sigmaPackCLE (ι := ι)) =
      fun z : Π j : κ, EuclideanSpace ℝ (ι j) => z k := by
    funext z
    ext i
    simp only [Function.comp_apply, sigmaPackCLE, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, eBlock_apply]
    change (∑ x : (j : κ) × ι j, (if x = ⟨k, i⟩ then (1 : ℝ) else 0) * (z x.1).ofLp x.2) =
      (z k).ofLp i
    rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hcomp, (measurePreserving_eval (fun j : κ =>
    tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι j)) 1 (ν j)) k).map_eq]

/-- Multivariate convolution-$t$ distribution
$\mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}(\mu, \Xi)$ of $Y = \mu + \Xi X$, where
$X \sim \text{convTBaseMeasure } \iota\ \nu$ (`Definition 1`). -/
def convTMeasure {α : Type*}
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    Measure (EuclideanSpace ℝ α) :=
  (convTBaseMeasure ι ν).map fun x => μ + Ξ.toEuclideanLin x

theorem convTMeasure_def {α : Type*}
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    convTMeasure ι μ Ξ ν = (convTBaseMeasure ι ν).map fun x => μ + Ξ.toEuclideanLin x := by
  rfl

theorem isProbabilityMeasure_convTMeasure {α : Type*} [Finite α]
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    IsProbabilityMeasure (convTMeasure ι μ Ξ ν) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have := isProbabilityMeasure_convTBaseMeasure ι hν
  rw [convTMeasure]
  infer_instance

/-- Closed-form joint density `(eq:MultConv-t-n2n)` for square invertible $\Xi$:
$f_Y(y) = |\det \Xi^{-1}| f_X(\Xi^{-1}(y - \mu))$. -/
def convTPDFReal (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  if Ξ.det ≠ 0 then
    |Ξ.det|⁻¹ * convTBasePDFReal ι ν (Ξ⁻¹.toEuclideanLin (y - μ))
  else 0

theorem convTPDFReal_of_det_ne_zero (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0) (ν : κ → WithTop ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTPDFReal ι μ Ξ ν y =
      |Ξ.det|⁻¹ * convTBasePDFReal ι ν (Ξ⁻¹.toEuclideanLin (y - μ)) := by
  simp [convTPDFReal, hΞ]

theorem convTPDFReal_nonneg (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : 0 ≤ convTPDFReal ι μ Ξ ν y := by
  by_cases hΞ : Ξ.det ≠ 0
  · rw [convTPDFReal_of_det_ne_zero ι μ hΞ]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (convTBasePDFReal_nonneg ι ν _)
  · simp [convTPDFReal, hΞ]

theorem convTPDFReal_pos (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    0 < convTPDFReal ι μ Ξ ν y := by
  rw [convTPDFReal_of_det_ne_zero ι μ hΞ]
  exact mul_pos (inv_pos.mpr (abs_pos.mpr hΞ)) (convTBasePDFReal_pos ι hν _)

@[fun_prop]
theorem measurable_convTPDFReal (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    Measurable (convTPDFReal ι μ Ξ ν) := by
  by_cases hΞ : Ξ.det ≠ 0
  · have hfun : convTPDFReal ι μ Ξ ν =
        fun y => |Ξ.det|⁻¹ * convTBasePDFReal ι ν (Ξ⁻¹.toEuclideanLin (y - μ)) :=
      funext (convTPDFReal_of_det_ne_zero ι μ hΞ ν)
    rw [hfun]
    refine Measurable.const_mul ?_ _
    exact (measurable_convTBasePDFReal ι ν).comp
      ((Ξ⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable).comp
        (measurable_id.sub measurable_const))
  · have hzero : convTPDFReal ι μ Ξ ν = fun _ => 0 :=
      funext fun y => by simp [convTPDFReal, hΞ]
    rw [hzero]
    exact measurable_const

/-- For invertible $\Xi$, `convTMeasure ι μ Ξ ν` has Lebesgue density `convTPDFReal ι μ Ξ ν`
(`(eq:MultConv-t-n2n)`). -/
theorem convTMeasure_eq_withDensity (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    convTMeasure ι μ Ξ ν =
      volume.withDensity fun y => ENNReal.ofReal (convTPDFReal ι μ Ξ ν y) := by
  let A : EuclideanSpace ℝ ((k : κ) × ι k) ≃L[ℝ] EuclideanSpace ℝ ((k : κ) × ι k) :=
    Ξ.toEuclideanCLE hΞ
  have hfun : (fun x => μ + Ξ.toEuclideanLin x) = fun x => μ + A x := by
    funext x
    simp [A]
  rw [convTMeasure, convTBaseMeasure_eq_withDensity ι hν, hfun,
    Measure.map_affine_withDensity volume A μ, Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [A, Matrix.toEuclideanCLE_symm_apply, convTPDFReal_of_det_ne_zero ι μ hΞ,
    abs_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]

end ConvolutionT

end Papers.arxiv_2404_00864
