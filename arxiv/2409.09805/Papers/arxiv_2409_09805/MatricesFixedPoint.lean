module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Instances.Matrix

/-!
# Abstract Mutual Control, Matrices Convergent to Zero, and Fixed-Point Theorems

This module formalizes the foundational algebraic, matrix-analytic, and fixed-point results of
Radu Precup and Andrei Stan, *On equilibrium in control problems with applications to evolution
systems* (`arXiv:2409.09805v1`), under standard Lean axioms:

1. **Abstract mutual control problem**: coupled operator equations subject to mutual
   controllability constraints, mutual controllability, and equivalence with set-valued fixed-point
   inclusions.
2. **Nonnegative matrices convergent to zero**: equivalence of $M^k \to 0$, complex spectral
   radius $\rho(M) < 1$, and invertibility of $I - M$ with entrywise nonnegative inverse
   $(I - M)^{-1} \ge 0$; componentwise vector comparison lemmas; the $2 \times 2$ trace-determinant
   criterion; and the Bielecki exponential weight factors together with the parameter-dependent
   $2 \times 2$ matrix $M(\theta)$ and characteristic function $h(\theta)$.
3. **Product Perov and Avramescu fixed-point theorems**: Perov's unique fixed-point theorem on a
   product of two complete metric spaces under a $2 \times 2$ matrix contraction, and Avramescu's
   coupled Schauder--Banach fixed-point theorem on $D_1 \times D_2$.

## Main declarations

* `Papers.arxiv_2409_09805.IsMutualControlSolution`,
  `Papers.arxiv_2409_09805.IsMutuallyControllable`,
  `Papers.arxiv_2409_09805.IsSetValuedMutualFixedPt`,
  `Papers.arxiv_2409_09805.isSetValuedMutualFixedPt_iff_isMutualControlSolution`.
* `Papers.arxiv_2409_09805.IsConvergentToZero`,
  `Papers.arxiv_2409_09805.isConvergentToZero_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2409_09805.isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`,
  `Papers.arxiv_2409_09805.isConvergentToZero_tfae`,
  `Papers.arxiv_2409_09805.vec_le_inv_one_sub_mulVec`,
  `Papers.arxiv_2409_09805.inv_one_sub_mulVec_le_of_mulVec_add_le`,
  `Papers.arxiv_2409_09805.mulVec_add_le_iff_inv_one_sub_mulVec_le_of_diag_le_one`,
  `Papers.arxiv_2409_09805.mulVec_inv_one_sub_mulVec_add_eq`,
  `Papers.arxiv_2409_09805.exists_pos_mulVec_add_le`.
* `Papers.arxiv_2409_09805.isConvergentToZero_fin_two_iff`,
  `Papers.arxiv_2409_09805.isConvergentToZero_fin_two_entry_iff`.
* `Papers.arxiv_2409_09805.expPosFactor`, `Papers.arxiv_2409_09805.expNegFactor`,
  `Papers.arxiv_2409_09805.bieleckiParamMatrix`, `Papers.arxiv_2409_09805.bieleckiCharFun`,
  `Papers.arxiv_2409_09805.isConvergentToZero_bieleckiParamMatrix_iff`,
  `Papers.arxiv_2409_09805.isConvergentToZero_bieleckiParamMatrix_zero_of_neg`,
  `Papers.arxiv_2409_09805.counterexample_lemma23_no_pos_critical_point`,
  `Papers.arxiv_2409_09805.bieleckiParamMatrix_no_critical_point_of_le`,
  `Papers.arxiv_2409_09805.existsUnique_pos_critical_point_bieleckiCharFun`,
  `Papers.arxiv_2409_09805.bieleckiParamMatrix_critical_point_dichotomy`,
  `Papers.arxiv_2409_09805.exists_bieleckiParamMatrix_convergent_pos_not_zero`.
* `Papers.arxiv_2409_09805.existsUnique_fixedPt_perov_prod`,
  `Papers.arxiv_2409_09805.existsUnique_fixedPt_perov_prod_of_isConvergentToZero`,
  `Papers.arxiv_2409_09805.existsUnique_snd_fixedPt_of_contraction`,
  `Papers.arxiv_2409_09805.exists_fixedPt_avramescu`.

## Source correspondence

From `main.tex`:

* Section 1 (lines 79--108, mutual control problem and set-valued fixed-point formulation):
  `IsMutualControlSolution`, `IsMutuallyControllable`, `IsSetValuedMutualFixedPt`,
  `isSetValuedMutualFixedPt_iff_isMutualControlSolution`.
* Section 2.3, Lemma 2.1 (`\label{caracterizare}`, lines 222--235):
  `IsConvergentToZero`, `isConvergentToZero_iff_spectralRadius_lt_one`,
  `isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`, `isConvergentToZero_tfae`.
* Section 2.3, Lemma 2.2 (`\label{lema2 matrici convergente la zero}`, lines 239--251):
  `isConvergentToZero_fin_two_iff`, `isConvergentToZero_fin_two_entry_iff`.
* Section 2.3, Lemma 2.3 (lines 253--305):
  `expPosFactor`, `expNegFactor`, `bieleckiParamMatrix`, `bieleckiCharFun`,
  `isConvergentToZero_bieleckiParamMatrix_iff`,
  `isConvergentToZero_bieleckiParamMatrix_zero_of_neg`,
  `counterexample_lemma23_no_pos_critical_point`,
  `bieleckiParamMatrix_no_critical_point_of_le`,
  `existsUnique_pos_critical_point_bieleckiCharFun`,
  `bieleckiParamMatrix_critical_point_dichotomy`,
  `exists_bieleckiParamMatrix_convergent_pos_not_zero`.
* Section 2.4, Theorem 2.4 (Perov, lines 311--336):
  `existsUnique_fixedPt_perov_prod`, `existsUnique_fixedPt_perov_prod_of_isConvergentToZero`.
* Section 2.4, Theorem 2.5 (Avramescu, lines 340--360):
  `existsUnique_snd_fixedPt_of_contraction`, `exists_fixedPt_avramescu`.

## Formalization Notes

* **Section 2.3, Lemma 2.3(ii)** (`arXiv:2409.09805v1`, lines 286--304): Under the stated
  assumptions $T > 0$, $0 \le a_{11} < 1$, $a_{12}, a_{21} \ge 0$, $0 < a_{22} < 1 / T$, and
  $h(0) \ge 0$, differentiating the integral representation
  $h(\theta) = (a_{11} - 1) + \int_0^T ((1 - a_{11}) a_{22} e^{-\theta s} +
  a_{12} a_{21} e^{\theta s})\, ds$ on $(0, \infty)$ yields
  $h'(\theta) = \int_0^T s (-(1 - a_{11}) a_{22} e^{-\theta s} + a_{12} a_{21} e^{\theta s})\, ds$,
  whose right-hand limit at $0^+$ is $\frac{T^2}{2} (a_{12} a_{21} - (1 - a_{11}) a_{22})$.
  When $(1 - a_{11}) a_{22} \le a_{12} a_{21}$ (for example $T = 1$, $a_{11} = 0$,
  $a_{12} = a_{21} = 1$, $a_{22} = 1 / 2$, formalized in
  `counterexample_lemma23_no_pos_critical_point`), $h'(\theta) > 0$ for every $\theta > 0$, so no
  critical point $\theta_1 > 0$ exists and $M(\theta)$ fails to converge to zero for all
  $\theta \ge 0$ (`bieleckiParamMatrix_no_critical_point_of_le`). A critical point $\theta_1 > 0$
  with $h'(\theta_1) = 0$ exists (and is unique) when $a_{12} a_{21} < (1 - a_{11}) a_{22}$, in
  which case both subcases (a) and (b) hold as stated
  (`existsUnique_pos_critical_point_bieleckiCharFun`,
  `bieleckiParamMatrix_critical_point_dichotomy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Filter Matrix Topology

/-! ### 1. Abstract mutual control problem -/

/-- A pair `(x, y) ∈ D₁ × D₂` is a solution of the abstract mutual control problem associated with
equations `E₁, E₂ : D₁ × D₂ → Z` and controllability sets `C₁ ⊆ D₁ × D₂`, `C₂ ⊆ D₂ × D₁` if
`E₁ (x, y) = 0`, `E₂ (x, y) = 0`, `(x, y) ∈ C₁`, and `(y, x) ∈ C₂`. -/
def IsMutualControlSolution {D₁ D₂ Z : Type*} [Zero Z]
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (E₁ E₂ : D₁ × D₂ → Z) (x : D₁) (y : D₂) : Prop :=
  E₁ (x, y) = 0 ∧ E₂ (x, y) = 0 ∧ (x, y) ∈ C₁ ∧ (y, x) ∈ C₂

/-- Definitional expansion of `IsMutualControlSolution`. -/
theorem isMutualControlSolution_def {D₁ D₂ Z : Type*} [Zero Z]
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (E₁ E₂ : D₁ × D₂ → Z) (x : D₁) (y : D₂) :
    IsMutualControlSolution C₁ C₂ E₁ E₂ x y =
      (E₁ (x, y) = 0 ∧ E₂ (x, y) = 0 ∧ (x, y) ∈ C₁ ∧ (y, x) ∈ C₂) := by
  rfl

/-- Logical characterization of `IsMutualControlSolution`. -/
@[simp, grind =]
theorem isMutualControlSolution_iff {D₁ D₂ Z : Type*} [Zero Z]
    {C₁ : Set (D₁ × D₂)} {C₂ : Set (D₂ × D₁)} {E₁ E₂ : D₁ × D₂ → Z} {x : D₁} {y : D₂} :
    IsMutualControlSolution C₁ C₂ E₁ E₂ x y ↔
      E₁ (x, y) = 0 ∧ E₂ (x, y) = 0 ∧ (x, y) ∈ C₁ ∧ (y, x) ∈ C₂ := by
  rfl

/-- An abstract mutual control problem `(C₁, C₂, E₁, E₂)` is mutually controllable if it admits at
least one solution `(x, y)`. -/
def IsMutuallyControllable {D₁ D₂ Z : Type*} [Zero Z]
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (E₁ E₂ : D₁ × D₂ → Z) : Prop :=
  ∃ x y, IsMutualControlSolution C₁ C₂ E₁ E₂ x y

/-- Definitional expansion of `IsMutuallyControllable`. -/
theorem isMutuallyControllable_def {D₁ D₂ Z : Type*} [Zero Z]
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (E₁ E₂ : D₁ × D₂ → Z) :
    IsMutuallyControllable C₁ C₂ E₁ E₂ = ∃ x y, IsMutualControlSolution C₁ C₂ E₁ E₂ x y := by
  rfl

/-- Logical characterization of `IsMutuallyControllable`. -/
@[simp, grind =]
theorem isMutuallyControllable_iff {D₁ D₂ Z : Type*} [Zero Z]
    {C₁ : Set (D₁ × D₂)} {C₂ : Set (D₂ × D₁)} {E₁ E₂ : D₁ × D₂ → Z} :
    IsMutuallyControllable C₁ C₂ E₁ E₂ ↔ ∃ x y, IsMutualControlSolution C₁ C₂ E₁ E₂ x y := by
  rfl

/-- Set-valued coupled fixed-point inclusion `x ∈ N₁ (x, y) ∧ y ∈ N₂ (x, y)` for set-valued
mappings `N₁ : D₁ × D₂ → Set D₁` and `N₂ : D₁ × D₂ → Set D₂`. -/
def IsSetValuedMutualFixedPt {D₁ D₂ : Type*}
    (N₁ : D₁ × D₂ → Set D₁) (N₂ : D₁ × D₂ → Set D₂) (x : D₁) (y : D₂) : Prop :=
  x ∈ N₁ (x, y) ∧ y ∈ N₂ (x, y)

/-- Definitional expansion of `IsSetValuedMutualFixedPt`. -/
theorem isSetValuedMutualFixedPt_def {D₁ D₂ : Type*}
    (N₁ : D₁ × D₂ → Set D₁) (N₂ : D₁ × D₂ → Set D₂) (x : D₁) (y : D₂) :
    IsSetValuedMutualFixedPt N₁ N₂ x y = (x ∈ N₁ (x, y) ∧ y ∈ N₂ (x, y)) := by
  rfl

/-- Logical characterization of `IsSetValuedMutualFixedPt`. -/
@[simp, grind =]
theorem isSetValuedMutualFixedPt_iff {D₁ D₂ : Type*}
    {N₁ : D₁ × D₂ → Set D₁} {N₂ : D₁ × D₂ → Set D₂} {x : D₁} {y : D₂} :
    IsSetValuedMutualFixedPt N₁ N₂ x y ↔ x ∈ N₁ (x, y) ∧ y ∈ N₂ (x, y) := by
  rfl

/-- Equivalence between the set-valued fixed-point inclusion associated with the solution-set
multifunctions `N₁ (x, y) = {u | E₁ (u, y) = 0 ∧ (u, y) ∈ C₁}` and
`N₂ (x, y) = {v | E₂ (x, v) = 0 ∧ (v, x) ∈ C₂}` and `IsMutualControlSolution`. -/
theorem isSetValuedMutualFixedPt_iff_isMutualControlSolution {D₁ D₂ Z : Type*} [Zero Z]
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (E₁ E₂ : D₁ × D₂ → Z) (x : D₁) (y : D₂) :
    IsSetValuedMutualFixedPt
        (fun p ↦ {u | E₁ (u, p.2) = 0 ∧ (u, p.2) ∈ C₁})
        (fun p ↦ {v | E₂ (p.1, v) = 0 ∧ (v, p.1) ∈ C₂}) x y ↔
      IsMutualControlSolution C₁ C₂ E₁ E₂ x y := by
  simp only [isSetValuedMutualFixedPt_iff, Set.mem_ofPred_eq, isMutualControlSolution_iff]
  tauto

/-! ### 2. Nonnegative matrices convergent to zero -/

/-- A real square matrix `M : Matrix n n ℝ` is convergent to zero if `M ^ k → 0` as `k → ∞` in
the entrywise topology on `Matrix n n ℝ`. -/
def IsConvergentToZero {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0)

/-- Definitional expansion of `IsConvergentToZero`. -/
theorem isConvergentToZero_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsConvergentToZero M = Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := by
  rfl

/-- Logical characterization of `IsConvergentToZero`. -/
@[simp, grind =]
theorem isConvergentToZero_iff {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} :
    IsConvergentToZero M ↔ Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := by
  rfl

section MatrixConvergence

private lemma matrix_mul_nonneg {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) : ∀ i j, 0 ≤ (A * B) i j := fun i j ↦
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private lemma matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (k : ℕ) (i j : n), 0 ≤ (A ^ k) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by rw [pow_succ]; exact matrix_mul_nonneg (matrix_pow_nonneg hA k) hA i j

section OperatorSpectral

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma spectralRadius_lt_one_of_tendsto_op {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hconv_op : Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0)) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hconv_op).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
  have hnorm_eq : ‖Mℂ ^ (N + 1)‖ = ‖M ^ (N + 1)‖ := by
    rw [show Mℂ ^ (N + 1) = (M ^ (N + 1)).map Complex.ofRealHom by
      simpa [Mℂ] using (map_pow Complex.ofRealHom.mapMatrix M (N + 1)).symm]
    simp [Matrix.linfty_opNorm_def, Complex.nnNorm_real]
  have hgr_lt : gelfandRadius Mℂ < 1 := by
    by_contra! hge
    have h1 : (1 : ℝ) ≤ gelfandRadius Mℂ ^ (N + 1) := by
      simpa using pow_le_pow_left₀ zero_le_one hge (N + 1)
    have := gelfandRadius_pow_le_norm_pow Mℂ (Nat.add_one_ne_zero N)
    have := hN (N + 1) (Nat.le_succ N)
    linarith
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_lt_one.mpr hgr_lt

private lemma exists_neumann_sum_op {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hρ : spectralRadius ℂ (M.map Complex.ofRealHom) < 1) :
    ∃ S : Matrix n n ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M ^ k) Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := by
  let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
  have hgr_lt : gelfandRadius Mℂ < 1 := ENNReal.ofReal_lt_one.mp hρ
  have hgr_nn : 0 ≤ gelfandRadius Mℂ := gelfandRadius_nonneg Mℂ
  set r : ℝ := (gelfandRadius Mℂ + 1) / 2 with hr_def
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Mℂ (r := r) (by linarith)
  have hbound : ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k := fun k ↦ by
    rw [show ‖M ^ k‖ = ‖Mℂ ^ k‖ by
      rw [show Mℂ ^ k = (M ^ k).map Complex.ofRealHom by
        simpa [Mℂ] using (map_pow Complex.ofRealHom.mapMatrix M k).symm]
      simp [Matrix.linfty_opNorm_def, Complex.nnNorm_real]]
    exact hC k
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul C
  obtain ⟨S, hS⟩ := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left C) hbound
  exact ⟨S, hS.tendsto_sum_nat, tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hgeom)⟩

end OperatorSpectral

private lemma spectralRadius_lt_one_of_isConvergentToZero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hconv : IsConvergentToZero M) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 :=
  spectralRadius_lt_one_of_tendsto_op <| by rwa [Matrix.linftyOpTopologicalSpace_eq n n ℝ]

private lemma exists_neumann_sum {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hρ : spectralRadius ℂ (M.map Complex.ofRealHom) < 1) :
    ∃ S : Matrix n n ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M ^ k) Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := by
  obtain ⟨S, hS, h0⟩ := exists_neumann_sum_op hρ
  rw [Matrix.linftyOpTopologicalSpace_eq n n ℝ] at hS h0
  exact ⟨S, hS, h0⟩

private lemma isUnit_and_inv_nonneg_of_spectralRadius_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : spectralRadius ℂ (M.map Complex.ofRealHom) < 1) :
    IsUnit (1 - M) ∧ ∀ i j, 0 ≤ ((1 - M)⁻¹) i j := by
  obtain ⟨S, hS, hpow⟩ := exists_neumann_sum hρ
  have h1sub : Filter.Tendsto (fun N : ℕ ↦ (1 : Matrix n n ℝ) - M ^ N) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hl : (1 - M) * S = 1 := tendsto_nhds_unique (by
    simpa [Function.comp_def, mul_neg_geom_sum] using
      ((continuous_const.matrix_mul continuous_id :
        Continuous fun X : Matrix n n ℝ ↦ (1 - M) * X).continuousAt.tendsto).comp hS) h1sub
  have hr : S * (1 - M) = 1 := tendsto_nhds_unique (by
    simpa [Function.comp_def, geom_sum_mul_neg] using
      ((continuous_id.matrix_mul continuous_const :
        Continuous fun X : Matrix n n ℝ ↦ X * (1 - M)).continuousAt.tendsto).comp hS) h1sub
  have hu : IsUnit (1 - M) := ⟨⟨1 - M, S, hl, hr⟩, rfl⟩
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hinv_eq : (1 - M)⁻¹ = S := by
    have h := congrArg ((1 - M)⁻¹ * ·) hl
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 - M) hdet, one_mul, mul_one] at h
    exact h.symm
  refine ⟨hu, fun i j ↦ ?_⟩
  rw [hinv_eq]
  refine ge_of_tendsto' (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS i) j) fun N ↦ ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ matrix_pow_nonneg hM k i j

private lemma isConvergentToZero_of_isUnit_one_sub_and_inv_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hu : IsUnit (1 - M)) (hinv : ∀ i j, 0 ≤ ((1 - M)⁻¹) i j) :
    IsConvergentToZero M := by
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hsum_le : ∀ (i j : n) (N : ℕ),
      ∑ k ∈ Finset.range N, (M ^ k) i j ≤ ((1 - M)⁻¹) i j := fun i j N ↦ by
    have hsum_eq : ∑ k ∈ Finset.range N, M ^ k = (1 - M)⁻¹ - (1 - M)⁻¹ * M ^ N := by
      calc ∑ k ∈ Finset.range N, M ^ k
          = ((1 - M)⁻¹ * (1 - M)) * ∑ k ∈ Finset.range N, M ^ k := by
            rw [Matrix.nonsing_inv_mul (1 - M) hdet, one_mul]
        _ = (1 - M)⁻¹ * ((1 - M) * ∑ k ∈ Finset.range N, M ^ k) := Matrix.mul_assoc _ _ _
        _ = (1 - M)⁻¹ - (1 - M)⁻¹ * M ^ N := by rw [mul_neg_geom_sum, mul_sub, mul_one]
    have hprod_nn := matrix_mul_nonneg hinv (matrix_pow_nonneg hM N) i j
    have heq := congr_fun (congr_fun hsum_eq i) j
    rw [Matrix.sum_apply, Matrix.sub_apply] at heq
    linarith
  rw [isConvergentToZero_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa using (summable_of_sum_range_le (fun k ↦ matrix_pow_nonneg hM k i j)
    (hsum_le i j)).tendsto_atTop_zero

/-- For an entrywise nonnegative matrix `M : Matrix n n ℝ`, `M ^ k → 0` as `k → ∞` if and only if
the complex spectral radius of `M` is strictly less than `1`. -/
theorem isConvergentToZero_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    IsConvergentToZero M ↔ spectralRadius ℂ (M.map Complex.ofRealHom) < 1 :=
  ⟨spectralRadius_lt_one_of_isConvergentToZero, fun hρ ↦ by
    rcases isUnit_and_inv_nonneg_of_spectralRadius_lt_one hM hρ with ⟨hu, hinv⟩
    exact isConvergentToZero_of_isUnit_one_sub_and_inv_nonneg hM hu hinv⟩

/-- For an entrywise nonnegative matrix `M : Matrix n n ℝ`, `M ^ k → 0` as `k → ∞` if and only if
`1 - M` is invertible and `(1 - M)⁻¹` has nonnegative entries. -/
theorem isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    IsConvergentToZero M ↔ IsUnit (1 - M) ∧ ∀ i j, 0 ≤ ((1 - M)⁻¹) i j :=
  ⟨fun hconv ↦ isUnit_and_inv_nonneg_of_spectralRadius_lt_one hM
      ((isConvergentToZero_iff_spectralRadius_lt_one hM).mp hconv),
    fun ⟨hu, hinv⟩ ↦ isConvergentToZero_of_isUnit_one_sub_and_inv_nonneg hM hu hinv⟩

/-- Three-way equivalence (`List.TFAE`) for an entrywise nonnegative matrix `M : Matrix n n ℝ`:
convergence `M ^ k → 0`, spectral radius `< 1`, and invertibility of `1 - M` with entrywise
nonnegative inverse. -/
theorem isConvergentToZero_tfae {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    List.TFAE
      [IsConvergentToZero M,
       spectralRadius ℂ (M.map Complex.ofRealHom) < 1,
       IsUnit (1 - M) ∧ ∀ i j, 0 ≤ ((1 - M)⁻¹) i j] := by
  tfae_have 1 ↔ 2 := isConvergentToZero_iff_spectralRadius_lt_one hM
  tfae_have 1 ↔ 3 := isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM
  tfae_finish

private lemma mulVec_mono_of_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {u v : n → ℝ} (huv : ∀ j, u j ≤ v j) (i : n) :
    (A *ᵥ u) i ≤ (A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hA i j)

private lemma mulVec_nonneg_of_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {u : n → ℝ} (hu : ∀ j, 0 ≤ u j) (i : n) :
    0 ≤ (A *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hu j)

/-- Vector comparison inequality for an entrywise nonnegative matrix `M` convergent to zero:
if `u ≤ M *ᵥ u + c` coordinatewise, then `u ≤ (1 - M)⁻¹ *ᵥ c` coordinatewise. -/
theorem vec_le_inv_one_sub_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    {u c : n → ℝ} (hle : ∀ i, u i ≤ (M *ᵥ u) i + c i) :
    ∀ i, u i ≤ ((1 - M)⁻¹ *ᵥ c) i := by
  obtain ⟨hu, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hsub : ∀ j, ((1 - M) *ᵥ u) j ≤ c j := fun j ↦ by
    have hj := hle j
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    linarith
  intro i
  have hmul := mulVec_mono_of_nonneg hinv hsub i
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (1 - M) hdet, Matrix.one_mulVec] at hmul

/-- Coordinatewise monotonicity of `(1 - M)⁻¹ *ᵥ ·` when `M` is entrywise nonnegative and
convergent to zero. -/
theorem inv_one_sub_mulVec_mono {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    {c d : n → ℝ} (hcd : ∀ i, c i ≤ d i) :
    ∀ i, ((1 - M)⁻¹ *ᵥ c) i ≤ ((1 - M)⁻¹ *ᵥ d) i := by
  obtain ⟨_, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  exact mulVec_mono_of_nonneg hinv hcd

/-- If `M *ᵥ r + c ≤ r` coordinatewise for an entrywise nonnegative matrix `M` convergent to zero,
then `(1 - M)⁻¹ *ᵥ c ≤ r` coordinatewise. -/
theorem inv_one_sub_mulVec_le_of_mulVec_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    {r c : n → ℝ} (hle : ∀ i, (M *ᵥ r) i + c i ≤ r i) :
    ∀ i, ((1 - M)⁻¹ *ᵥ c) i ≤ r i := by
  obtain ⟨hu, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hsub : ∀ j, c j ≤ ((1 - M) *ᵥ r) j := fun j ↦ by
    have hj := hle j
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    linarith
  intro i
  have hmul := mulVec_mono_of_nonneg hinv hsub i
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (1 - M) hdet, Matrix.one_mulVec] at hmul

/-- When `1 - M` is entrywise nonnegative (i.e., `M` is diagonal with diagonal entries `≤ 1`),
`M *ᵥ r + c ≤ r` coordinatewise is equivalent to `(1 - M)⁻¹ *ᵥ c ≤ r` coordinatewise. -/
theorem mulVec_add_le_iff_inv_one_sub_mulVec_le_of_diag_le_one {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    (h1M : ∀ i j, 0 ≤ (1 - M) i j) {r c : n → ℝ} :
    (∀ i, (M *ᵥ r) i + c i ≤ r i) ↔ (∀ i, ((1 - M)⁻¹ *ᵥ c) i ≤ r i) := by
  refine ⟨inv_one_sub_mulVec_le_of_mulVec_add_le hM hconv, fun hle i ↦ ?_⟩
  obtain ⟨hu, -⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hmul := mulVec_mono_of_nonneg h1M hle i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - M) hdet, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hmul
  linarith

/-- Fixed-point identity `M *ᵥ ((1 - M)⁻¹ *ᵥ c) + c = (1 - M)⁻¹ *ᵥ c` whenever `M` is entrywise
nonnegative and convergent to zero. -/
theorem mulVec_inv_one_sub_mulVec_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M) (c : n → ℝ) :
    M *ᵥ ((1 - M)⁻¹ *ᵥ c) + c = (1 - M)⁻¹ *ᵥ c := by
  obtain ⟨hu, -⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu
  have hc : (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - M) hdet, Matrix.one_mulVec]
  calc
    M *ᵥ ((1 - M)⁻¹ *ᵥ c) + c
        = M *ᵥ ((1 - M)⁻¹ *ᵥ c) + (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ c) := by rw [hc]
    _ = (M + (1 - M)) *ᵥ ((1 - M)⁻¹ *ᵥ c) := (Matrix.add_mulVec _ _ _).symm
    _ = (1 : Matrix n n ℝ) *ᵥ ((1 - M)⁻¹ *ᵥ c) := by rw [add_sub_cancel]
    _ = (1 - M)⁻¹ *ᵥ c := Matrix.one_mulVec _

/-- For `c ≥ 0` and an entrywise nonnegative matrix `M` convergent to zero,
`c ≤ (1 - M)⁻¹ *ᵥ c` coordinatewise. -/
theorem self_le_inv_one_sub_mulVec_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    {c : n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∀ i, c i ≤ ((1 - M)⁻¹ *ᵥ c) i := by
  obtain ⟨_, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM).mp hconv
  have hv_nn : ∀ j, 0 ≤ ((1 - M)⁻¹ *ᵥ c) j := mulVec_nonneg_of_nonneg hinv hc
  have hMv_nn : ∀ i, 0 ≤ (M *ᵥ ((1 - M)⁻¹ *ᵥ c)) i := mulVec_nonneg_of_nonneg hM hv_nn
  intro i
  have heq := congr_fun (mulVec_inv_one_sub_mulVec_add_eq hM hconv c) i
  simp only [Pi.add_apply] at heq
  linarith [hMv_nn i]

/-- For `c ≥ 0` and an entrywise nonnegative matrix `M` convergent to zero, there exists a
strictly positive vector `r > 0` satisfying both `M *ᵥ r + c ≤ r` and `(1 - M)⁻¹ *ᵥ c ≤ r`. -/
theorem exists_pos_mulVec_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    {c : n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∃ r : n → ℝ, (∀ i, 0 < r i) ∧ (∀ i, (M *ᵥ r) i + c i ≤ r i) ∧
      (∀ i, ((1 - M)⁻¹ *ᵥ c) i ≤ r i) := by
  let d : n → ℝ := fun i ↦ c i + 1
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by dsimp [d]; linarith [hc i]
  let r : n → ℝ := (1 - M)⁻¹ *ᵥ d
  have hr_pos : ∀ i, 0 < r i := fun i ↦
    (hd_pos i).trans_le (self_le_inv_one_sub_mulVec_of_nonneg hM hconv (fun j ↦ (hd_pos j).le) i)
  have hMr : ∀ i, (M *ᵥ r) i + c i ≤ r i := fun i ↦ by
    have heq := congr_fun (mulVec_inv_one_sub_mulVec_add_eq hM hconv d) i
    simp only [Pi.add_apply] at heq
    dsimp [r, d] at heq ⊢
    linarith
  exact ⟨r, hr_pos, hMr, inv_one_sub_mulVec_le_of_mulVec_add_le hM hconv hMr⟩

/-! ### 3. Two-by-two matrices convergent to zero -/

/-- Trace-determinant characterization of convergence to zero for an entrywise nonnegative
`2 × 2` real matrix `M`: `IsConvergentToZero M` holds if and only if `M 0 0 < 1`, `M 1 1 < 1`,
and `M.trace < 1 + M.det`. -/
theorem isConvergentToZero_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    IsConvergentToZero M ↔ M 0 0 < 1 ∧ M 1 1 < 1 ∧ M.trace < 1 + M.det := by
  rw [isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM]
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have hdet_eq : (1 - M).det = 1 + M.det - M.trace := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
      h01, h10, Fin.isValue]
    ring
  have hdet_prod : (1 - M).det = (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0 := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq, h01, h10, Fin.isValue]
    ring
  have hadj00 : (1 - M).adjugate 0 0 = 1 - M 1 1 := by simp [Matrix.adjugate_fin_two]
  have hadj01 : (1 - M).adjugate 0 1 = M 0 1 := by simp [Matrix.adjugate_fin_two, h01]
  have hadj10 : (1 - M).adjugate 1 0 = M 1 0 := by simp [Matrix.adjugate_fin_two, h10]
  have hadj11 : (1 - M).adjugate 1 1 = 1 - M 0 0 := by simp [Matrix.adjugate_fin_two]
  constructor
  · rintro ⟨hu, hinv⟩
    have hdet_ne : (1 - M).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (1 - M)).mp hu)
    let d : ℝ := (1 - M).det
    have hd_sq : 0 < d ^ 2 := sq_pos_of_ne_zero hdet_ne
    have hmul_entry : ∀ i j, 0 ≤ d * (1 - M).adjugate i j := fun i j ↦ by
      have hij : 0 ≤ d⁻¹ * (1 - M).adjugate i j := by
        simpa [Matrix.inv_def, d, Ring.inverse_eq_inv'] using hinv i j
      have h := mul_nonneg hd_sq.le hij
      have hcancel : d ^ 2 * (d⁻¹ * (1 - M).adjugate i j) = d * (1 - M).adjugate i j := by
        field_simp [hdet_ne]
      rwa [hcancel] at h
    have hm00 : 0 ≤ d * (1 - M 1 1) := by simpa [hadj00] using hmul_entry 0 0
    have hm01 : 0 ≤ d * M 0 1 := by simpa [hadj01] using hmul_entry 0 1
    have hm10 : 0 ≤ d * M 1 0 := by simpa [hadj10] using hmul_entry 1 0
    have hm11 : 0 ≤ d * (1 - M 0 0) := by simpa [hadj11] using hmul_entry 1 1
    have hm01_nn : 0 ≤ M 0 1 := hM 0 1
    have hm10_nn : 0 ≤ M 1 0 := hM 1 0
    have hd_pos : 0 < d := by
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · have hz01 : M 0 1 = 0 := by nlinarith
        have hz10 : M 1 0 = 0 := by nlinarith
        have hd_nn : 0 ≤ d := by dsimp [d]; rw [hdet_prod, hz01, hz10]; nlinarith
        linarith
      · exact hpos
    have hM00_lt : M 0 0 < 1 := by
      rcases eq_or_lt_of_le (by nlinarith : M 0 0 ≤ 1) with heq | hlt
      · exfalso; have : d ≤ 0 := by dsimp [d]; rw [hdet_prod, heq]; nlinarith
        linarith
      · exact hlt
    have hM11_lt : M 1 1 < 1 := by
      rcases eq_or_lt_of_le (by nlinarith : M 1 1 ≤ 1) with heq | hlt
      · exfalso; have : d ≤ 0 := by dsimp [d]; rw [hdet_prod, heq]; nlinarith
        linarith
      · exact hlt
    exact ⟨hM00_lt, hM11_lt, by dsimp [d] at hd_pos; linarith [hdet_eq]⟩
  · rintro ⟨h00, h11, htr⟩
    have hd_pos : 0 < (1 - M).det := by linarith [hdet_eq]
    refine ⟨(Matrix.isUnit_iff_isUnit_det (1 - M)).mpr (isUnit_iff_ne_zero.mpr hd_pos.ne'), ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩
      · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hadj00]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith)
      · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hadj01]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (hM 0 1)
    · refine ⟨?_, ?_⟩
      · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hadj10]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (hM 1 0)
      · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hadj11]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith)

/-- Entrywise characterization of convergence to zero for an entrywise nonnegative `2 × 2` real
matrix `M`. -/
theorem isConvergentToZero_fin_two_entry_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    IsConvergentToZero M ↔
      M 0 0 < 1 ∧ M 1 1 < 1 ∧ M 0 0 + M 1 1 < 1 + M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  rw [isConvergentToZero_fin_two_iff hM, Matrix.trace_fin_two, Matrix.det_fin_two, add_sub_assoc]

/-! ### 4. Bielecki exponential factors and parameter-dependent `2 × 2` matrix -/

/-- Positive Bielecki exponential integral factor `(e ^ (θ * T) - 1) / θ` with continuous value `T`
at `θ = 0`. -/
def expPosFactor (T θ : ℝ) : ℝ :=
  if θ = 0 then T else (Real.exp (θ * T) - 1) / θ

/-- Definitional expansion of `expPosFactor`. -/
theorem expPosFactor_def (T θ : ℝ) :
    expPosFactor T θ = if θ = 0 then T else (Real.exp (θ * T) - 1) / θ := by
  rfl

/-- Evaluation of `expPosFactor` at `θ = 0`. -/
@[simp, grind =]
theorem expPosFactor_zero (T : ℝ) : expPosFactor T 0 = T := by
  simp [expPosFactor]

/-- Evaluation of `expPosFactor` for `θ ≠ 0`. -/
theorem expPosFactor_of_ne_zero (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    expPosFactor T θ = (Real.exp (θ * T) - 1) / θ := by
  simp [expPosFactor, hθ]

/-- Negative Bielecki exponential integral factor `(1 - e ^ (-(θ * T))) / θ` with continuous value
`T` at `θ = 0`. -/
def expNegFactor (T θ : ℝ) : ℝ :=
  if θ = 0 then T else (1 - Real.exp (-(θ * T))) / θ

/-- Definitional expansion of `expNegFactor`. -/
theorem expNegFactor_def (T θ : ℝ) :
    expNegFactor T θ = if θ = 0 then T else (1 - Real.exp (-(θ * T))) / θ := by
  rfl

/-- Evaluation of `expNegFactor` at `θ = 0`. -/
@[simp, grind =]
theorem expNegFactor_zero (T : ℝ) : expNegFactor T 0 = T := by
  simp [expNegFactor]

/-- Evaluation of `expNegFactor` for `θ ≠ 0`. -/
theorem expNegFactor_of_ne_zero (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    expNegFactor T θ = (1 - Real.exp (-(θ * T))) / θ := by
  simp [expNegFactor, hθ]

/-- Symmetry relation `expNegFactor T θ = expPosFactor T (-θ)`. -/
theorem expNegFactor_eq_expPosFactor_neg (T θ : ℝ) :
    expNegFactor T θ = expPosFactor T (-θ) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [expNegFactor_of_ne_zero T hθ, expPosFactor_of_ne_zero T (neg_ne_zero.mpr hθ), neg_mul]
    ring

/-- Integral representation `expPosFactor T θ = ∫ s in 0..T, Real.exp (θ * s)`. -/
theorem expPosFactor_eq_integral (T θ : ℝ) :
    expPosFactor T θ = ∫ s in (0 : ℝ)..T, Real.exp (θ * s) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [expPosFactor_of_ne_zero T hθ]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ Real.exp (θ * s) / θ) (Real.exp (θ * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ θ * u) θ s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul θ
      simpa only [mul_div_cancel_right₀ _ hθ] using hlin.exp.div_const θ
    have hint : IntervalIntegrable (fun s ↦ Real.exp (θ * s)) MeasureTheory.volume 0 T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]

/-- Integral representation `expNegFactor T θ = ∫ s in 0..T, Real.exp (-(θ * s))`. -/
theorem expNegFactor_eq_integral (T θ : ℝ) :
    expNegFactor T θ = ∫ s in (0 : ℝ)..T, Real.exp (-(θ * s)) := by
  rw [expNegFactor_eq_expPosFactor_neg, expPosFactor_eq_integral]
  simp only [neg_mul]

/-- For `0 ≤ T`, `expPosFactor T θ` is nonnegative for every `θ : ℝ`. -/
theorem expPosFactor_nonneg {T : ℝ} (hT : 0 ≤ T) (θ : ℝ) : 0 ≤ expPosFactor T θ := by
  rw [expPosFactor_eq_integral]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦ (Real.exp_pos _).le

/-- For `0 ≤ T`, `expNegFactor T θ` is nonnegative for every `θ : ℝ`. -/
theorem expNegFactor_nonneg {T : ℝ} (hT : 0 ≤ T) (θ : ℝ) : 0 ≤ expNegFactor T θ := by
  rw [expNegFactor_eq_expPosFactor_neg]
  exact expPosFactor_nonneg hT (-θ)

/-- For `0 < T`, `expPosFactor T θ` is strictly positive for every `θ : ℝ`. -/
theorem expPosFactor_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < expPosFactor T θ := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · rw [expPosFactor_of_ne_zero T hneg.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hT))) hneg
  · simpa using hT
  · rw [expPosFactor_of_ne_zero T hpos.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hT))) hpos

/-- For `0 < T`, `expNegFactor T θ` is strictly positive for every `θ : ℝ`. -/
theorem expNegFactor_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < expNegFactor T θ := by
  rw [expNegFactor_eq_expPosFactor_neg]
  exact expPosFactor_pos hT (-θ)

/-- For `0 ≤ T` and `0 ≤ θ`, `expNegFactor T θ ≤ T`. -/
theorem expNegFactor_le_of_nonneg {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    expNegFactor T θ ≤ T := by
  rw [expNegFactor_eq_integral]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) T, Real.exp (-(θ * s)) ≤ 1 := fun s hs ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hs.1))
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(θ * s))) MeasureTheory.volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 T
  calc
    (∫ s in (0 : ℝ)..T, Real.exp (-(θ * s)))
        ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hT hint intervalIntegrable_const hbound
    _ = T := by simp

/-- Parameter-dependent `2 × 2` Bielecki contraction matrix `M(θ)` with entries
`![![a₁₁, a₁₂ * expPosFactor T θ], ![a₂₁, a₂₂ * expNegFactor T θ]]`. -/
def bieleckiParamMatrix (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a₁₁, a₁₂ * expPosFactor T θ], ![a₂₁, a₂₂ * expNegFactor T θ]]

/-- Definitional expansion of `bieleckiParamMatrix`. -/
theorem bieleckiParamMatrix_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      Matrix.of ![![a₁₁, a₁₂ * expPosFactor T θ], ![a₂₁, a₂₂ * expNegFactor T θ]] := by
  rfl

/-- Characteristic scalar function `h(θ) = tr(M(θ)) - 1 - det(M(θ))` governing convergence to
zero of `bieleckiParamMatrix`. -/
def bieleckiCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : ℝ :=
  (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ).trace - 1 -
    (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ).det

/-- Definitional expansion of `bieleckiCharFun`. -/
theorem bieleckiCharFun_def (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ).trace - 1 -
        (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ).det := by
  rfl

/-- Explicit entrywise expansion of `bieleckiCharFun`. -/
theorem bieleckiCharFun_eq (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      a₁₁ + a₂₂ * expNegFactor T θ - 1 - a₁₁ * a₂₂ * expNegFactor T θ +
        a₁₂ * a₂₁ * expPosFactor T θ := by
  simp only [bieleckiCharFun, bieleckiParamMatrix, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Integral representation of `bieleckiCharFun`. -/
theorem bieleckiCharFun_eq_integral (T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ =
      (a₁₁ - 1) + ∫ s in (0 : ℝ)..T,
        ((1 - a₁₁) * a₂₂ * Real.exp (-(θ * s)) + a₁₂ * a₂₁ * Real.exp (θ * s)) := by
  have hint₁ : IntervalIntegrable (fun s ↦ Real.exp (-(θ * s))) MeasureTheory.volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 T
  have hint₂ : IntervalIntegrable (fun s ↦ Real.exp (θ * s)) MeasureTheory.volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add (hint₁.const_mul _) (hint₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← expNegFactor_eq_integral, ← expPosFactor_eq_integral, bieleckiCharFun_eq]
  ring

/-- Evaluation of `bieleckiCharFun` at `θ = 0`. -/
@[simp]
theorem bieleckiCharFun_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 =
      (a₁₁ - 1) + ((1 - a₁₁) * a₂₂ + a₁₂ * a₂₁) * T := by
  rw [bieleckiCharFun_eq, expNegFactor_zero, expPosFactor_zero]
  ring

/-- Under `0 < T`, `0 ≤ a₁₁ < 1`, `a₁₂, a₂₁ ≥ 0`, `0 ≤ a₂₂ < 1 / T`, and `θ ≥ 0`, the matrix
`bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ` converges to zero if and only if
`bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ < 0`. -/
theorem isConvergentToZero_bieleckiParamMatrix_iff {T a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 < T) (ha₁₁₀ : 0 ≤ a₁₁) (ha₁₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₂₀ : 0 ≤ a₂₂) (ha₂₂₁ : a₂₂ < 1 / T) (hθ : 0 ≤ θ) :
    IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
      bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ < 0 := by
  have hM_nn : ∀ i j, 0 ≤ bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ i j := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨ha₁₁₀, mul_nonneg ha₁₂ (expPosFactor_nonneg hT.le θ)⟩
    · exact ⟨ha₂₁, mul_nonneg ha₂₂₀ (expNegFactor_nonneg hT.le θ)⟩
  rw [isConvergentToZero_fin_two_iff hM_nn]
  have h11_lt : a₂₂ * expNegFactor T θ < 1 :=
    (mul_le_mul_of_nonneg_left (expNegFactor_le_of_nonneg hT.le hθ) ha₂₂₀).trans_lt
      ((lt_div_iff₀ hT).mp ha₂₂₁)
  simp only [bieleckiCharFun_def, bieleckiParamMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨_, _, htr⟩ ↦ by linarith, fun hlt ↦ ⟨ha₁₁₁, h11_lt, by linarith⟩⟩

/-- If `bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0` under the standing nonnegative bounds, then
`bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ 0` converges to zero. -/
theorem isConvergentToZero_bieleckiParamMatrix_zero_of_neg {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha₁₁₀ : 0 ≤ a₁₁) (ha₁₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₂₀ : 0 < a₂₂) (ha₂₂₁ : a₂₂ < 1 / T)
    (h0 : bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 < 0) :
    IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ 0) :=
  (isConvergentToZero_bieleckiParamMatrix_iff hT ha₁₁₀ ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀.le ha₂₂₁ le_rfl).mpr h0

section BieleckiCalculus

private lemma continuous_expPosFactor (T : ℝ) : Continuous (expPosFactor T) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hθ : θ = 0
  · subst hθ
    rw [ContinuousAt, expPosFactor_zero, Metric.tendsto_nhds]
    intro ε hε
    have hlin : HasDerivAt (fun u : ℝ ↦ u * T) T 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const T
    have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T)) T 0 := by
      simpa only [zero_mul, Real.exp_zero, one_mul] using hlin.exp
    have hslope := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hderiv) ε hε
    rw [eventually_nhdsWithin_iff] at hslope
    filter_upwards [hslope] with u hu
    by_cases hu0 : u = 0
    · subst hu0; simpa using hε
    · have hval := hu hu0
      rw [expPosFactor_of_ne_zero T hu0]
      simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using hval
  · have hcont : ContinuousAt (fun u : ℝ ↦ (Real.exp (u * T) - 1) / u) θ :=
      (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
        continuous_const).continuousAt).div continuousAt_id hθ
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hθ] with u hu
    exact (expPosFactor_of_ne_zero T hu).symm

private lemma continuous_bieleckiCharFun (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    Continuous (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) := by
  have hexpPos : Continuous (expPosFactor T) := continuous_expPosFactor T
  have hexpNeg : Continuous (expNegFactor T) := by
    have heq : expNegFactor T = fun θ ↦ expPosFactor T (-θ) :=
      funext (expNegFactor_eq_expPosFactor_neg T)
    rw [heq]
    exact hexpPos.comp continuous_neg
  have hexp : bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ = fun θ ↦
      a₁₁ + a₂₂ * expNegFactor T θ - 1 - a₁₁ * a₂₂ * expNegFactor T θ +
        a₁₂ * a₂₁ * expPosFactor T θ := funext (bieleckiCharFun_eq T a₁₁ a₁₂ a₂₁ a₂₂)
  rw [hexp]
  exact (((continuous_const.add (continuous_const.mul hexpNeg)).sub continuous_const).sub
    (continuous_const.mul hexpNeg)).add (continuous_const.mul hexpPos)

private lemma hasDerivAt_expPosFactor_closed_form (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (expPosFactor T) (((θ * T - 1) * Real.exp (θ * T) + 1) / θ ^ 2) θ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ u * T) T θ := by
    simpa only [one_mul] using (hasDerivAt_id' θ).mul_const T
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.exp (u * T) - 1) (Real.exp (θ * T) * T) θ :=
    hlin.exp.sub_const 1
  have hquot : HasDerivAt (fun u : ℝ ↦ (Real.exp (u * T) - 1) / u)
      (((θ * T - 1) * Real.exp (θ * T) + 1) / θ ^ 2) θ := by
    refine (hnum.div (hasDerivAt_id' θ) hθ).congr_deriv ?_
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hθ] with u hu
  exact expPosFactor_of_ne_zero T hu

private lemma integral_mul_exp_eq (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) =
      ((θ * T - 1) * Real.exp (θ * T) + 1) / θ ^ 2 := by
  have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ((θ * s - 1) * Real.exp (θ * s)) / θ ^ 2)
        (s * Real.exp (θ * s)) s := fun s _ ↦ by
    have hθs : HasDerivAt (fun u : ℝ ↦ θ * u) θ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul θ
    have hlin : HasDerivAt (fun u : ℝ ↦ θ * u - 1) θ s := hθs.sub_const 1
    refine ((hlin.mul hθs.exp).div_const (θ ^ 2)).congr_deriv ?_
    field_simp [hθ]
    ring
  have hint_s : IntervalIntegrable (fun s ↦ s * Real.exp (θ * s)) MeasureTheory.volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
  ring

private lemma hasDerivAt_expPosFactor_of_ne_zero (T : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (expPosFactor T) (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) θ := by
  rw [integral_mul_exp_eq T hθ]
  exact hasDerivAt_expPosFactor_closed_form T hθ

private lemma hasDerivAt_bieleckiCharFun_of_ne_zero (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ}
    (hθ : θ ≠ 0) :
    HasDerivAt (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂)
      (∫ s in (0 : ℝ)..T,
        s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ * s)) + a₁₂ * a₂₁ * Real.exp (θ * s))) θ := by
  have hpos : HasDerivAt (expPosFactor T) (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) θ :=
    hasDerivAt_expPosFactor_of_ne_zero T hθ
  have hneg : HasDerivAt (expNegFactor T) (-(∫ s in (0 : ℝ)..T, s * Real.exp (-(θ * s)))) θ := by
    have heq : expNegFactor T = expPosFactor T ∘ Neg.neg :=
      funext (expNegFactor_eq_expPosFactor_neg T)
    rw [heq]
    have hcomp :=
      (hasDerivAt_expPosFactor_of_ne_zero T (neg_ne_zero.mpr hθ)).comp θ (hasDerivAt_neg θ)
    simpa only [neg_mul, mul_neg, mul_one] using hcomp
  have hexp : bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ = fun u ↦
      (a₁₁ - 1) + (1 - a₁₁) * a₂₂ * expNegFactor T u + a₁₂ * a₂₁ * expPosFactor T u := by
    ext u; rw [bieleckiCharFun_eq]; ring
  rw [hexp]
  have hcomb := ((hasDerivAt_const θ (a₁₁ - 1)).add (hneg.const_mul ((1 - a₁₁) * a₂₂))).add
    (hpos.const_mul (a₁₂ * a₂₁))
  refine hcomb.congr_deriv ?_
  have hint₁ : IntervalIntegrable (fun s ↦ s * Real.exp (-(θ * s))) MeasureTheory.volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 T
  have hint₂ : IntervalIntegrable (fun s ↦ s * Real.exp (θ * s)) MeasureTheory.volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hint_eq : (∫ s in (0 : ℝ)..T,
        s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ * s)) + a₁₂ * a₂₁ * Real.exp (θ * s))) =
      -((1 - a₁₁) * a₂₂) * (∫ s in (0 : ℝ)..T, s * Real.exp (-(θ * s))) +
        (a₁₂ * a₂₁) * (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint₁.const_mul _) (hint₂.const_mul _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq]
  ring

private lemma deriv_bieleckiCharFun_closed_form (T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ =
      (a₁₂ * a₂₁ * ((θ * T - 1) * Real.exp (θ * T) + 1) -
        (1 - a₁₁) * a₂₂ * (1 - (θ * T + 1) * Real.exp (-(θ * T)))) / θ ^ 2 := by
  have hpos_int := integral_mul_exp_eq T hθ
  have hneg_int : (∫ s in (0 : ℝ)..T, s * Real.exp (-(θ * s))) =
      (1 - (θ * T + 1) * Real.exp (-(θ * T))) / θ ^ 2 := by
    have h := integral_mul_exp_eq T (neg_ne_zero.mpr hθ)
    simp only [neg_mul] at h
    rw [h]
    ring
  rw [(hasDerivAt_bieleckiCharFun_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ).deriv]
  have hint₁ : IntervalIntegrable (fun s ↦ s * Real.exp (-(θ * s))) MeasureTheory.volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 T
  have hint₂ : IntervalIntegrable (fun s ↦ s * Real.exp (θ * s)) MeasureTheory.volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  rw [show (∫ s in (0 : ℝ)..T,
        s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ * s)) + a₁₂ * a₂₁ * Real.exp (θ * s))) =
      -((1 - a₁₁) * a₂₂) * (∫ s in (0 : ℝ)..T, s * Real.exp (-(θ * s))) +
        (a₁₂ * a₂₁) * (∫ s in (0 : ℝ)..T, s * Real.exp (θ * s)) by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint₁.const_mul _) (hint₂.const_mul _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring]
  rw [hpos_int, hneg_int]
  ring

private lemma strictMonoOn_deriv_bieleckiCharFun {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 < a₂₂) :
    StrictMonoOn (deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂)) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [Set.mem_Ioi] at hθ₁ hθ₂
  rw [(hasDerivAt_bieleckiCharFun_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ₁.ne').deriv,
    (hasDerivAt_bieleckiCharFun_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ₂.ne').deriv]
  have hint (θ : ℝ) : IntervalIntegrable (fun s ↦
      s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ * s)) + a₁₂ * a₂₁ * Real.exp (θ * s)))
      MeasureTheory.volume 0 T :=
    (continuous_id.mul (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).const_mul _).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _))
      ).intervalIntegrable 0 T
  rw [← sub_pos, ← intervalIntegral.integral_sub (hint θ₂) (hint θ₁)]
  have hA : 0 < (1 - a₁₁) * a₂₂ := mul_pos (sub_pos.mpr ha₁₁) ha₂₂
  have hB : 0 ≤ a₁₂ * a₂₁ := mul_nonneg ha₁₂ ha₂₁
  refine intervalIntegral.integral_pos hT (by fun_prop) (fun s hs ↦ ?_) ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
  · have hs0 : 0 ≤ s := hs.1.le
    have he_neg : Real.exp (-(θ₂ * s)) ≤ Real.exp (-(θ₁ * s)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlt.le hs0))
    have he_pos : Real.exp (θ₁ * s) ≤ Real.exp (θ₂ * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le hs0)
    have hdiff : 0 ≤ (1 - a₁₁) * a₂₂ * (Real.exp (-(θ₁ * s)) - Real.exp (-(θ₂ * s))) +
        a₁₂ * a₂₁ * (Real.exp (θ₂ * s) - Real.exp (θ₁ * s)) :=
      add_nonneg (mul_nonneg hA.le (sub_nonneg.mpr he_neg))
        (mul_nonneg hB (sub_nonneg.mpr he_pos))
    have heq : s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ₂ * s)) + a₁₂ * a₂₁ * Real.exp (θ₂ * s)) -
          s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ₁ * s)) + a₁₂ * a₂₁ * Real.exp (θ₁ * s)) =
        s * ((1 - a₁₁) * a₂₂ * (Real.exp (-(θ₁ * s)) - Real.exp (-(θ₂ * s))) +
          a₁₂ * a₂₁ * (Real.exp (θ₂ * s) - Real.exp (θ₁ * s))) := by ring
    rw [heq]
    exact mul_nonneg hs0 hdiff
  · have he_neg : Real.exp (-(θ₂ * T)) < Real.exp (-(θ₁ * T)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hlt hT))
    have he_pos : Real.exp (θ₁ * T) < Real.exp (θ₂ * T) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hT)
    have hdiff : 0 < (1 - a₁₁) * a₂₂ * (Real.exp (-(θ₁ * T)) - Real.exp (-(θ₂ * T))) +
        a₁₂ * a₂₁ * (Real.exp (θ₂ * T) - Real.exp (θ₁ * T)) :=
      add_pos_of_pos_of_nonneg (mul_pos hA (sub_pos.mpr he_neg))
        (mul_nonneg hB (sub_nonneg.mpr he_pos.le))
    have heq : T * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ₂ * T)) + a₁₂ * a₂₁ * Real.exp (θ₂ * T)) -
          T * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ₁ * T)) + a₁₂ * a₂₁ * Real.exp (θ₁ * T)) =
        T * ((1 - a₁₁) * a₂₂ * (Real.exp (-(θ₁ * T)) - Real.exp (-(θ₂ * T))) +
          a₁₂ * a₂₁ * (Real.exp (θ₂ * T) - Real.exp (θ₁ * T))) := by ring
    rw [heq]
    exact mul_pos hT hdiff

/-- When `(1 - a₁₁) * a₂₂ ≤ a₁₂ * a₂₁` and `0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0`, the
derivative of `bieleckiCharFun` is strictly positive on `(0, ∞)`, so no positive critical point
exists and `bieleckiParamMatrix` fails to converge to zero for all `θ ≥ 0`. -/
theorem bieleckiParamMatrix_no_critical_point_of_le {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha₁₁₀ : 0 ≤ a₁₁) (ha₁₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₂₀ : 0 < a₂₂) (ha₂₂₁ : a₂₂ < 1 / T)
    (h0 : 0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0)
    (hle : (1 - a₁₁) * a₂₂ ≤ a₁₂ * a₂₁) :
    (∀ θ > 0, 0 < deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ) ∧
      (∀ θ ≥ 0, ¬ IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ)) := by
  have hA : 0 < (1 - a₁₁) * a₂₂ := mul_pos (sub_pos.mpr ha₁₁₁) ha₂₂₀
  have hderiv_pos : ∀ θ > 0, 0 < deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ := by
    intro θ hθ
    rw [(hasDerivAt_bieleckiCharFun_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ.ne').deriv]
    refine intervalIntegral.integral_pos hT (by fun_prop) (fun s hs ↦ ?_) ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
    · have hs0 : 0 ≤ s := hs.1.le
      have he1 : Real.exp (-(θ * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le hs0))
      have he2 : 1 ≤ Real.exp (θ * s) := Real.one_le_exp (mul_nonneg hθ.le hs0)
      exact mul_nonneg hs0 (by nlinarith)
    · have he1 : Real.exp (-(θ * T)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hθ hT))
      have he2 : 1 < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
      exact mul_pos hT (by nlinarith)
  have hmono : StrictMonoOn (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂).continuousOn fun θ hθ ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hθ
    exact hderiv_pos θ hθ
  refine ⟨hderiv_pos, fun θ hθ ↦ ?_⟩
  rw [isConvergentToZero_bieleckiParamMatrix_iff hT ha₁₁₀ ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀.le ha₂₂₁ hθ]
  have hge : bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ :=
    hmono.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hθ hθ
  linarith

/-- Counterexample showing that under `T = 1`, `a₁₁ = 0`, `a₁₂ = 1`, `a₂₁ = 1`, `a₂₂ = 1 / 2`,
all nonnegative parameter bounds and `0 ≤ bieleckiCharFun 1 0 1 1 (1 / 2) 0` hold, yet
`bieleckiCharFun 1 0 1 1 (1 / 2)` has no positive critical point `θ₁ > 0`. -/
theorem counterexample_lemma23_no_pos_critical_point :
    (0 : ℝ) < 1 ∧
      ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1) ∧
      (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 1 ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1) ∧
      0 ≤ bieleckiCharFun 1 0 1 1 (1 / 2) 0 ∧
      ¬ ∃ θ₁ : ℝ, 0 < θ₁ ∧ deriv (bieleckiCharFun 1 0 1 1 (1 / 2)) θ₁ = 0 := by
  have h0 : 0 ≤ bieleckiCharFun 1 0 1 1 (1 / 2) 0 := by rw [bieleckiCharFun_zero]; norm_num
  have hpos := (bieleckiParamMatrix_no_critical_point_of_le (T := 1) (a₁₁ := 0) (a₁₂ := 1)
    (a₂₁ := 1) (a₂₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num)).1
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, h0, ?_⟩
  rintro ⟨θ₁, hθ₁, hcrit⟩
  exact (hpos θ₁ hθ₁).ne' hcrit

private lemma quadratic_le_exp_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hint_lhs : (∫ s in (0 : ℝ)..x, (1 + s)) = x + x ^ 2 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2) (1 + s) s :=
      fun s _ ↦ by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          simpa using (hasDerivAt_pow 2 s).div_const 2
        exact (hasDerivAt_id' s).add hsq
    have hi : IntervalIntegrable (fun s : ℝ ↦ 1 + s) MeasureTheory.volume 0 x :=
      (continuous_const.add continuous_id).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  have hint_rhs : (∫ s in (0 : ℝ)..x, Real.exp s) = Real.exp x - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_exp s)
      (Real.continuous_exp.intervalIntegrable 0 x), Real.exp_zero]
  have hle : (∫ s in (0 : ℝ)..x, (1 + s)) ≤ ∫ s in (0 : ℝ)..x, Real.exp s :=
    intervalIntegral.integral_mono_on hx
      ((continuous_const.add continuous_id).intervalIntegrable 0 x)
      (Real.continuous_exp.intervalIntegrable 0 x)
      fun s _ ↦ by linarith [Real.add_one_le_exp s]
  linarith

/-- When `a₁₂ * a₂₁ < (1 - a₁₁) * a₂₂` under `0 < T`, `a₁₁ < 1`, `a₁₂, a₂₁ ≥ 0`, `0 < a₂₂ < 1 / T`,
and `0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0`, there exists a unique `θ₁ > 0` with
`deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ₁ = 0`. -/
theorem existsUnique_pos_critical_point_bieleckiCharFun {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha₁₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₂₀ : 0 < a₂₂) (ha₂₂₁ : a₂₂ < 1 / T)
    (h0 : 0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0)
    (hlt : a₁₂ * a₂₁ < (1 - a₁₁) * a₂₂) :
    ∃! θ₁ : ℝ, 0 < θ₁ ∧ deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ₁ = 0 := by
  let A : ℝ := (1 - a₁₁) * a₂₂
  let B : ℝ := a₁₂ * a₂₁
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr ha₁₁₁) ha₂₂₀
  have hB_pos : 0 < B := by
    have h0_val := h0; rw [bieleckiCharFun_zero] at h0_val
    have hpos_gap : 0 < (1 - a₁₁) * (1 - a₂₂ * T) :=
      mul_pos (sub_pos.mpr ha₁₁₁) (sub_pos.mpr ((lt_div_iff₀ hT).mp ha₂₂₁))
    exact (mul_pos_iff_of_pos_right hT).mp (by dsimp [B]; nlinarith)
  have hratio : 1 < A / B := (one_lt_div hB_pos).mpr hlt
  let θ_small : ℝ := Real.log (A / B) / (2 * T)
  have hθ_small_pos : 0 < θ_small := div_pos (Real.log_pos hratio) (mul_pos two_pos hT)
  have hderiv_neg : deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ_small < 0 := by
    rw [(hasDerivAt_bieleckiCharFun_of_ne_zero T a₁₁ a₁₂ a₂₁ a₂₂ hθ_small_pos.ne').deriv]
    let f_int : ℝ → ℝ := fun s ↦
      -(s * (-(1 - a₁₁) * a₂₂ * Real.exp (-(θ_small * s)) + a₁₂ * a₂₁ * Real.exp (θ_small * s)))
    have hneg_int : 0 < ∫ s in (0 : ℝ)..T, f_int s := by
      refine intervalIntegral.integral_pos hT (by dsimp [f_int]; fun_prop) (fun s hs ↦ ?_)
        ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · have hs0 : 0 ≤ s := hs.1.le
        have hsT : s ≤ T := hs.2
        have hexp2 : 2 * (θ_small * s) ≤ Real.log (A / B) := by
          have h2T : 2 * (θ_small * T) = Real.log (A / B) := by
            dsimp [θ_small]; field_simp [hT.ne']
          exact (by nlinarith : 2 * (θ_small * s) ≤ 2 * (θ_small * T)).trans_eq h2T
        have hBA : B * Real.exp (2 * (θ_small * s)) ≤ A := (le_div_iff₀' hB_pos).mp
          (by rw [← Real.exp_log (div_pos hA_pos hB_pos)]; exact Real.exp_le_exp.mpr hexp2)
        have hsplit : B * Real.exp (θ_small * s) ≤ A * Real.exp (-(θ_small * s)) := by
          have hmul := mul_le_mul_of_nonneg_right hBA (Real.exp_pos (-(θ_small * s))).le
          have hexp_cancel : Real.exp (2 * (θ_small * s)) * Real.exp (-(θ_small * s)) =
              Real.exp (θ_small * s) := by rw [← Real.exp_add]; congr 1; ring
          rwa [mul_assoc, hexp_cancel] at hmul
        have heq : f_int s = s * (A * Real.exp (-(θ_small * s)) - B * Real.exp (θ_small * s)) := by
          dsimp [f_int, A, B]; ring
        rw [heq]
        exact mul_nonneg hs0 (sub_nonneg.mpr hsplit)
      · have hexp2 : 2 * (θ_small * (T / 2)) < Real.log (A / B) := by
          have hhalf : 2 * (θ_small * (T / 2)) = Real.log (A / B) / 2 := by
            dsimp [θ_small]; field_simp [hT.ne']
          rw [hhalf]; linarith [Real.log_pos hratio]
        have hBA : B * Real.exp (2 * (θ_small * (T / 2))) < A := (lt_div_iff₀' hB_pos).mp
          (by rw [← Real.exp_log (div_pos hA_pos hB_pos)]; exact Real.exp_lt_exp.mpr hexp2)
        have hsplit : B * Real.exp (θ_small * (T / 2)) < A * Real.exp (-(θ_small * (T / 2))) := by
          have hmul := mul_lt_mul_of_pos_right hBA (Real.exp_pos (-(θ_small * (T / 2))))
          have hexp_cancel : Real.exp (2 * (θ_small * (T / 2))) *
                Real.exp (-(θ_small * (T / 2))) = Real.exp (θ_small * (T / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rwa [mul_assoc, hexp_cancel] at hmul
        have heq : f_int (T / 2) =
            (T / 2) * (A * Real.exp (-(θ_small * (T / 2))) -
              B * Real.exp (θ_small * (T / 2))) := by dsimp [f_int, A, B]; ring
        rw [heq]
        exact mul_pos (half_pos hT) (sub_pos.mpr hsplit)
    dsimp [f_int] at hneg_int
    rw [intervalIntegral.integral_neg] at hneg_int
    linarith
  let θ_large : ℝ := max (θ_small + 1) ((A / B + 2) / T)
  have hθ_lt : θ_small < θ_large := by
    dsimp [θ_large]; linarith [le_max_left (θ_small + 1) ((A / B + 2) / T)]
  have hθ_large_pos : 0 < θ_large := hθ_small_pos.trans hθ_lt
  have hderiv_pos : 0 < deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ_large := by
    rw [deriv_bieleckiCharFun_closed_form T a₁₁ a₁₂ a₂₁ a₂₂ hθ_large_pos.ne']
    have hθT_ge : A / B + 2 ≤ θ_large * T := (div_le_iff₀ hT).mp (le_max_right _ _)
    have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
    have hexp_gt : A / B < Real.exp (θ_large * T) := by
      linarith [Real.add_one_le_exp (θ_large * T)]
    have hB_exp : A < B * Real.exp (θ_large * T) := (div_lt_iff₀' hB_pos).mp hexp_gt
    have hB_term : B * Real.exp (θ_large * T) ≤
        B * ((θ_large * T - 1) * Real.exp (θ_large * T) + 1) := by
      have hexp_pos := Real.exp_pos (θ_large * T); nlinarith
    have hA_term : A * (1 - (θ_large * T + 1) * Real.exp (-(θ_large * T))) ≤ A := by
      have hpos_tail : 0 < (θ_large * T + 1) * Real.exp (-(θ_large * T)) :=
        mul_pos (by linarith) (Real.exp_pos _)
      nlinarith
    have hnum_pos : 0 < a₁₂ * a₂₁ * ((θ_large * T - 1) * Real.exp (θ_large * T) + 1) -
        (1 - a₁₁) * a₂₂ * (1 - (θ_large * T + 1) * Real.exp (-(θ_large * T))) := by
      dsimp [A, B] at hB_exp hB_term hA_term; linarith
    exact div_pos hnum_pos (sq_pos_of_pos hθ_large_pos)
  have hcont_deriv : ContinuousOn (deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂))
      (Set.Icc θ_small θ_large) := by
    let g : ℝ → ℝ := fun θ ↦
      (a₁₂ * a₂₁ * ((θ * T - 1) * Real.exp (θ * T) + 1) -
        (1 - a₁₁) * a₂₂ * (1 - (θ * T + 1) * Real.exp (-(θ * T)))) / θ ^ 2
    have hg_cont : ContinuousOn g (Set.Icc θ_small θ_large) :=
      ContinuousOn.div (by fun_prop) (continuousOn_pow 2) fun θ hθ ↦
        pow_ne_zero 2 (hθ_small_pos.trans_le hθ.1).ne'
    exact hg_cont.congr fun θ hθ ↦
      deriv_bieleckiCharFun_closed_form T a₁₁ a₁₂ a₂₁ a₂₂ (hθ_small_pos.trans_le hθ.1).ne'
  obtain ⟨θ₁, hθ₁_mem, hθ₁_zero⟩ :=
    intermediate_value_Icc hθ_lt.le hcont_deriv ⟨hderiv_neg.le, hderiv_pos.le⟩
  have hθ₁_pos : 0 < θ₁ := hθ_small_pos.trans_le hθ₁_mem.1
  have hstrict := strictMonoOn_deriv_bieleckiCharFun hT ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀
  refine ⟨θ₁, ⟨hθ₁_pos, hθ₁_zero⟩, fun θ₂ ⟨hθ₂_pos, hθ₂_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy θ₂ θ₁ with hlt' | rfl | hgt'
  · linarith [hstrict hθ₂_pos hθ₁_pos hlt']
  · rfl
  · linarith [hstrict hθ₁_pos hθ₂_pos hgt']

/-- Complete critical-point dichotomy for `bieleckiParamMatrix` when
`a₁₂ * a₂₁ < (1 - a₁₁) * a₂₂` and `0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0`: there exists a unique
critical point `θ₁ > 0` of `bieleckiCharFun`; if `bieleckiCharFun ... θ₁ < 0`, convergence to zero
on `[0, ∞)` holds precisely on an open interval `(θ₁_low, θ₁_high)` bounded by zeroes of
`bieleckiCharFun`; if `0 ≤ bieleckiCharFun ... θ₁`, `bieleckiParamMatrix` fails to converge to zero
for all `θ ≥ 0`. -/
theorem bieleckiParamMatrix_critical_point_dichotomy {T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha₁₁₀ : 0 ≤ a₁₁) (ha₁₁₁ : a₁₁ < 1) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₂₀ : 0 < a₂₂) (ha₂₂₁ : a₂₂ < 1 / T)
    (h0 : 0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ 0)
    (hlt : a₁₂ * a₂₁ < (1 - a₁₁) * a₂₂) :
    ∃! θ₁ : ℝ, 0 < θ₁ ∧ deriv (bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂) θ₁ = 0 ∧
      ((bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ < 0 →
          ∃ θ₁_low θ₁_high : ℝ, 0 ≤ θ₁_low ∧ θ₁_low < θ₁ ∧ θ₁ < θ₁_high ∧
            bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁_low = 0 ∧
            bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁_high = 0 ∧
            ∀ θ ≥ 0, IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
              θ ∈ Set.Ioo θ₁_low θ₁_high) ∧
        (0 ≤ bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂ θ₁ →
          ∀ θ ≥ 0, ¬ IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ))) := by
  let h := bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂
  obtain ⟨θ₁, ⟨hθ₁_pos, hθ₁_crit⟩, hθ₁_uniq⟩ :=
    existsUnique_pos_critical_point_bieleckiCharFun hT ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀ ha₂₂₁ h0 hlt
  have hstrict_d := strictMonoOn_deriv_bieleckiCharFun hT ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀
  have h_cont : Continuous h := continuous_bieleckiCharFun T a₁₁ a₁₂ a₂₁ a₂₂
  have h_anti : StrictAntiOn h (Set.Icc 0 θ₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 θ₁) h_cont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have hd := hstrict_d hθ.1 hθ₁_pos hθ.2
    dsimp [h] at hd ⊢; linarith
  have h_mono : StrictMonoOn h (Set.Ici θ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici θ₁) h_cont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hθ
    have hd := hstrict_d hθ₁_pos (hθ₁_pos.trans hθ) hθ
    dsimp [h] at hd ⊢; linarith
  have hB_pos : 0 < a₁₂ * a₂₁ := by
    have h0_val := h0; rw [bieleckiCharFun_zero] at h0_val
    have hpos_gap : 0 < (1 - a₁₁) * (1 - a₂₂ * T) :=
      mul_pos (sub_pos.mpr ha₁₁₁) (sub_pos.mpr ((lt_div_iff₀ hT).mp ha₂₂₁))
    exact (mul_pos_iff_of_pos_right hT).mp (by nlinarith)
  have hsub_a : h θ₁ < 0 →
      ∃ θ₁_low θ₁_high : ℝ, 0 ≤ θ₁_low ∧ θ₁_low < θ₁ ∧ θ₁ < θ₁_high ∧
        h θ₁_low = 0 ∧ h θ₁_high = 0 ∧
        ∀ θ ≥ 0, IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) ↔
          θ ∈ Set.Ioo θ₁_low θ₁_high := by
    intro hneg
    obtain ⟨θ_low, hθ_low_mem, hθ_low_eq⟩ :=
      intermediate_value_Icc' hθ₁_pos.le h_cont.continuousOn ⟨hneg.le, h0⟩
    have hθ_low_lt : θ_low < θ₁ :=
      (eq_or_lt_of_le hθ_low_mem.2).resolve_left fun heq ↦ by rw [heq] at hθ_low_eq; linarith
    let θ_big : ℝ := max (θ₁ + 1) (4 / (a₁₂ * a₂₁ * T ^ 2))
    have hθ_big_gt : θ₁ < θ_big := by
      dsimp [θ_big]; linarith [le_max_left (θ₁ + 1) (4 / (a₁₂ * a₂₁ * T ^ 2))]
    have hθ_big_pos : 0 < θ_big := hθ₁_pos.trans hθ_big_gt
    have hh_big_pos : 0 < h θ_big := by
      dsimp [h]; rw [bieleckiCharFun_eq]
      have hexp_pos : T + θ_big * T ^ 2 / 2 ≤ expPosFactor T θ_big := by
        rw [expPosFactor_of_ne_zero T hθ_big_pos.ne', le_div_iff₀ hθ_big_pos]
        nlinarith [quadratic_le_exp_nonneg (mul_nonneg hθ_big_pos.le hT.le)]
      have hexp_neg_nn : 0 ≤ (1 - a₁₁) * a₂₂ * expNegFactor T θ_big :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ha₁₁₁.le) ha₂₂₀.le)
          (expNegFactor_nonneg hT.le θ_big)
      have hprod_ge : 4 ≤ θ_big * (a₁₂ * a₂₁ * T ^ 2) :=
        (div_le_iff₀ (mul_pos hB_pos (sq_pos_of_pos hT))).mp (le_max_right _ _)
      have hB_term : 2 ≤ a₁₂ * a₂₁ * expPosFactor T θ_big := by
        have h1 := mul_le_mul_of_nonneg_left hexp_pos hB_pos.le
        have h2 := mul_nonneg hB_pos.le hT.le
        nlinarith
      linarith [show a₁₁ + a₂₂ * expNegFactor T θ_big - 1 - a₁₁ * a₂₂ * expNegFactor T θ_big +
          a₁₂ * a₂₁ * expPosFactor T θ_big =
        (a₁₁ - 1) + (1 - a₁₁) * a₂₂ * expNegFactor T θ_big +
          a₁₂ * a₂₁ * expPosFactor T θ_big by ring]
    obtain ⟨θ_high, hθ_high_mem, hθ_high_eq⟩ :=
      intermediate_value_Icc hθ_big_gt.le h_cont.continuousOn ⟨hneg.le, hh_big_pos.le⟩
    have hθ_high_gt : θ₁ < θ_high :=
      (eq_or_lt_of_le hθ_high_mem.1).resolve_left fun heq ↦ by rw [← heq] at hθ_high_eq; linarith
    refine ⟨θ_low, θ_high, hθ_low_mem.1, hθ_low_lt, hθ_high_gt, hθ_low_eq, hθ_high_eq,
      fun θ hθ ↦ ?_⟩
    rw [isConvergentToZero_bieleckiParamMatrix_iff hT ha₁₁₀ ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀.le ha₂₂₁ hθ]
    change h θ < 0 ↔ θ ∈ Set.Ioo θ_low θ_high
    rw [Set.mem_Ioo]
    rcases le_or_gt θ θ_low with hle_low | hgt_low
    · have hge0 : 0 ≤ h θ := by
        linarith [h_anti.antitoneOn ⟨hθ, hle_low.trans hθ_low_lt.le⟩ hθ_low_mem hle_low]
      exact ⟨fun hlt0 ↦ absurd hlt0 (not_lt.mpr hge0), fun ⟨hlt_low, _⟩ ↦
        absurd hlt_low (not_lt.mpr hle_low)⟩
    · rcases le_or_gt θ θ₁ with hle_crit | hgt_crit
      · have hlt0 : h θ < 0 := by linarith [h_anti hθ_low_mem ⟨hθ, hle_crit⟩ hgt_low]
        exact ⟨fun _ ↦ ⟨hgt_low, hle_crit.trans_lt hθ_high_gt⟩, fun _ ↦ hlt0⟩
      · rcases lt_or_ge θ θ_high with hlt_high | hge_high
        · have hlt0 : h θ < 0 := by linarith [h_mono hgt_crit.le hθ_high_gt.le hlt_high]
          exact ⟨fun _ ↦ ⟨hgt_low, hlt_high⟩, fun _ ↦ hlt0⟩
        · have hge0 : 0 ≤ h θ := by
            linarith [h_mono.monotoneOn hθ_high_gt.le hgt_crit.le hge_high]
          exact ⟨fun hlt0 ↦ absurd hlt0 (not_lt.mpr hge0), fun ⟨_, hlt_high⟩ ↦
            absurd hlt_high (not_lt.mpr hge_high)⟩
  have hsub_b : 0 ≤ h θ₁ →
      ∀ θ ≥ 0, ¬ IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) := by
    intro hnn θ hθ
    rw [isConvergentToZero_bieleckiParamMatrix_iff hT ha₁₁₀ ha₁₁₁ ha₁₂ ha₂₁ ha₂₂₀.le ha₂₂₁ hθ]
    change ¬ h θ < 0
    rcases le_or_gt θ θ₁ with hle_crit | hgt_crit
    · linarith [h_anti.antitoneOn ⟨hθ, hle_crit⟩ ⟨hθ₁_pos.le, le_rfl⟩ hle_crit]
    · linarith [h_mono.monotoneOn (le_rfl : θ₁ ∈ Set.Ici θ₁) hgt_crit.le hgt_crit.le]
  refine ⟨θ₁, ⟨hθ₁_pos, hθ₁_crit, hsub_a, hsub_b⟩, fun θ₂ ⟨hθ₂_pos, hθ₂_crit, _⟩ ↦
    hθ₁_uniq θ₂ ⟨hθ₂_pos, hθ₂_crit⟩⟩

/-- Concrete parameter witness (`T = 1, a₁₁ = 0, a₁₂ = 3 / 20, a₂₁ = 1, a₂₂ = 9 / 10`) showing
that `bieleckiParamMatrix` can fail to converge to zero at `θ = 0` while converging to zero at a
strictly positive Bielecki weight `θ > 0`. -/
theorem exists_bieleckiParamMatrix_convergent_pos_not_zero :
    ∃ T a₁₁ a₁₂ a₂₁ a₂₂ : ℝ,
      0 < T ∧ 0 ≤ a₁₁ ∧ a₁₁ < 1 ∧ 0 ≤ a₁₂ ∧ 0 ≤ a₂₁ ∧ 0 < a₂₂ ∧ a₂₂ < 1 / T ∧
        ¬ IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ 0) ∧
        ∃ θ > 0, IsConvergentToZero (bieleckiParamMatrix T a₁₁ a₁₂ a₂₁ a₂₂ θ) := by
  refine ⟨1, 0, 3 / 20, 1, 9 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, 1, zero_lt_one, ?_⟩
  · rw [isConvergentToZero_bieleckiParamMatrix_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl, bieleckiCharFun_zero]
    norm_num
  · rw [isConvergentToZero_bieleckiParamMatrix_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one, bieleckiCharFun_eq,
      expNegFactor_of_ne_zero 1 one_ne_zero, expPosFactor_of_ne_zero 1 one_ne_zero]
    have hpow4 : (3 / 4 : ℝ) ^ 4 ≤ Real.exp (-1 / 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 4)]) 4
    have hexp_neg1 : (81 / 256 : ℝ) ≤ Real.exp (-1) := by
      have heq : Real.exp (-1 / 4) ^ 4 = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow4; linarith
    have hexp_pos1 : Real.exp 1 ≤ (256 / 81 : ℝ) := by
      have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
      have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    norm_num
    linarith

end BieleckiCalculus

end MatrixConvergence

/-! ### 5. Perov and Avramescu fixed-point theorems -/

section FixedPointTheorems

private def prodDistVec {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    (p q : X₁ × X₂) : Fin 2 → ℝ :=
  ![dist p.1 q.1, dist p.2 q.2]

/-- **Perov's fixed-point theorem on a Cartesian product of two complete metric spaces**:
if `N₁ : X₁ × X₂ → X₁` and `N₂ : X₁ × X₂ → X₂` satisfy the `2 × 2` vector Lipschitz inequality
controlled by an entrywise nonnegative matrix `M` with complex spectral radius `< 1`, then
`(N₁, N₂)` admits a unique fixed point `p = (N₁ p, N₂ p)`. -/
theorem existsUnique_fixedPt_perov_prod {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    {N₁ : X₁ × X₂ → X₁} {N₂ : X₁ × X₂ → X₂} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j)
    (hρ : spectralRadius ℂ (M.map Complex.ofRealHom) < 1)
    (hcontr : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v ∧
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) := by
  let f : X₁ × X₂ → X₁ × X₂ := fun p ↦ (N₁ p, N₂ p)
  have hf_contr : ∀ (p q : X₁ × X₂) (i : Fin 2),
      prodDistVec (f p) (f q) i ≤ (M.mulVec (prodDistVec p q)) i := fun p q i ↦ by
    obtain ⟨h0, h1⟩ := hcontr p.1 q.1 p.2 q.2
    fin_cases i
    · simpa [prodDistVec, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [prodDistVec, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hiter : ∀ (k : ℕ) (p q : X₁ × X₂) (i : Fin 2),
      prodDistVec (f^[k] p) (f^[k] q) i ≤ ((M ^ k).mulVec (prodDistVec p q)) i := fun k ↦ by
    induction k with
    | zero => intro p q i; simp
    | succ k ih =>
      intro p q i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
        ← Matrix.mulVec_mulVec]
      exact (hf_contr _ _ i).trans <|
        Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ mul_le_mul_of_nonneg_left (ih p q j) (hM i j)
  let p₀ : X₁ × X₂ := (Classical.arbitrary X₁, Classical.arbitrary X₂)
  obtain ⟨S, hS, hconv⟩ := exists_neumann_sum hρ
  have hsumm : ∀ i j : Fin 2, Summable (fun k : ℕ ↦ (M ^ k) i j) := fun i j ↦
    ⟨S i j, (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ matrix_pow_nonneg hM k i j) _).mpr
      (by simpa [Matrix.sum_apply] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS i) j)⟩
  have hbound : ∀ i : Fin 2,
      Summable (fun k : ℕ ↦ ((M ^ k).mulVec (prodDistVec p₀ (f p₀))) i) := fun i ↦
    show Summable (fun k ↦ ∑ j : Fin 2, (M ^ k) i j * prodDistVec p₀ (f p₀) j) from
      summable_sum fun j _ ↦ (hsumm i j).mul_right _
  have hstep : ∀ (k : ℕ) (i : Fin 2),
      prodDistVec (f^[k] p₀) (f^[k + 1] p₀) i ≤ ((M ^ k).mulVec (prodDistVec p₀ (f p₀))) i :=
    fun k i ↦ by rw [Function.iterate_succ_apply]; exact hiter k p₀ (f p₀) i
  obtain ⟨l₁, hl₁⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_dist_le_of_summable _ (fun k ↦ hstep k 0) (hbound 0)
  obtain ⟨l₂, hl₂⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_dist_le_of_summable _ (fun k ↦ hstep k 1) (hbound 1)
  have hdist : ∀ i : Fin 2,
      Filter.Tendsto (fun k : ℕ ↦ prodDistVec (f^[k] p₀) (l₁, l₂) i) Filter.atTop (nhds 0) :=
    fun i ↦ by fin_cases i <;> [exact tendsto_iff_dist_tendsto_zero.mp hl₁;
      exact tendsto_iff_dist_tendsto_zero.mp hl₂]
  have hfix : (l₁, l₂) = f (l₁, l₂) := by
    have hzero : ∀ i : Fin 2, prodDistVec (l₁, l₂) (f (l₁, l₂)) i = 0 := fun i ↦ by
      refine le_antisymm ?_ (by fin_cases i <;> exact dist_nonneg)
      have h1 := ((hdist i).comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦
        (by fin_cases i <;> exact dist_comm _ _ :
          prodDistVec (f^[k + 1] p₀) (l₁, l₂) i = prodDistVec (l₁, l₂) (f^[k + 1] p₀) i)
      have h2 : Filter.Tendsto (fun k : ℕ ↦ (M.mulVec (prodDistVec (f^[k] p₀) (l₁, l₂))) i)
          Filter.atTop (nhds 0) := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          ((hdist 0).const_mul (M i 0)).add ((hdist 1).const_mul (M i 1))
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa only [add_zero] using h1.add h2) fun k ↦ ?_
      have htri : prodDistVec (l₁, l₂) (f (l₁, l₂)) i ≤ prodDistVec (l₁, l₂) (f^[k + 1] p₀) i +
          prodDistVec (f^[k + 1] p₀) (f (l₁, l₂)) i := by fin_cases i <;> exact dist_triangle _ _ _
      have hstep' := hf_contr (f^[k] p₀) (l₁, l₂) i
      rw [← Function.iterate_succ_apply' f k p₀] at hstep'; linarith
    exact Prod.ext (dist_eq_zero.mp (hzero 0)) (dist_eq_zero.mp (hzero 1))
  refine ⟨(l₁, l₂), hfix, fun q hq ↦ ?_⟩
  have hzero : ∀ i : Fin 2, prodDistVec q (l₁, l₂) i = 0 := fun i ↦ by
    refine le_antisymm ?_ (by fin_cases i <;> exact dist_nonneg)
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ((M ^ k).mulVec (prodDistVec q (l₁, l₂))) i)
        Filter.atTop (nhds 0) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv i) 0).mul_const _).add
          ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv i) 1).mul_const _)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
    have h := hiter k q (l₁, l₂) i
    rwa [Function.IsFixedPt.iterate (f := f) hq.symm k,
      Function.IsFixedPt.iterate (f := f) hfix.symm k] at h
  exact Prod.ext (dist_eq_zero.mp (hzero 0)) (dist_eq_zero.mp (hzero 1))

/-- Variant of `existsUnique_fixedPt_perov_prod` phrased directly in terms of
`IsConvergentToZero M`. -/
theorem existsUnique_fixedPt_perov_prod_of_isConvergentToZero {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    {N₁ : X₁ × X₂ → X₁} {N₂ : X₁ × X₂ → X₂} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hconv : IsConvergentToZero M)
    (hcontr : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v ∧
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) :=
  existsUnique_fixedPt_perov_prod hM ((isConvergentToZero_iff_spectralRadius_lt_one hM).mp hconv)
    hcontr

/-- Parameterized Banach fixed-point lemma for the second component: if `N₂ (x, ·)` is an
`L`-contraction on a nonempty complete metric space `D₂` with `0 ≤ L < 1`, then for every `x`
there exists a unique `y : D₂` satisfying `N₂ (x, y) = y`. -/
theorem existsUnique_snd_fixedPt_of_contraction {α D₂ : Type*}
    [MetricSpace D₂] [CompleteSpace D₂] [Nonempty D₂]
    {N₂ : α × D₂ → D₂} {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hN₂_contr : ∀ (x : α) (y y' : D₂), dist (N₂ (x, y)) (N₂ (x, y')) ≤ L * dist y y')
    (x : α) :
    ∃! y : D₂, N₂ (x, y) = y := by
  let K : NNReal := ⟨L, hL₀⟩
  have hK : K < 1 := by exact_mod_cast hL₁
  have hcontr : ContractingWith K (fun y ↦ N₂ (x, y)) :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun y y' ↦ hN₂_contr x y y'⟩
  exact ⟨ContractingWith.fixedPoint (fun y ↦ N₂ (x, y)) hcontr,
    hcontr.fixedPoint_isFixedPt, fun y hy ↦ hcontr.fixedPoint_unique hy⟩

/-- **Avramescu's fixed-point theorem**: let `D₁` be a nonempty closed convex subset of a real
normed space `Y` and `D₂` a nonempty complete metric space. If `N₁ : D₁ × D₂ → D₁` and
`N₂ : D₁ × D₂ → D₂` are continuous, the image of `N₁` is relatively compact in `Y`, and `N₂` is a
uniform `L`-contraction in its second variable (`0 ≤ L < 1`), then there exists `p : D₁ × D₂` with
`N₁ p = p.1` and `N₂ p = p.2`. -/
theorem exists_fixedPt_avramescu {Y D₂ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MetricSpace D₂] [CompleteSpace D₂] [Nonempty D₂]
    {D₁ : Set Y} (hD₁_ne : D₁.Nonempty) (hD₁_closed : IsClosed D₁) (hD₁_conv : Convex ℝ D₁)
    {N₁ : D₁ × D₂ → D₁} {N₂ : D₁ × D₂ → D₂}
    (hN₁_cont : Continuous N₁) (hN₂_cont : Continuous N₂)
    (hN₁_compact : IsCompact (closure (Set.range (fun p : D₁ × D₂ ↦ (N₁ p : Y)))))
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hN₂_contr : ∀ (x : D₁) (y y' : D₂), dist (N₂ (x, y)) (N₂ (x, y')) ≤ L * dist y y') :
    ∃ p : D₁ × D₂, N₁ p = p.1 ∧ N₂ p = p.2 := by
  let φ : D₁ → D₂ := fun x ↦
    Classical.choose (existsUnique_snd_fixedPt_of_contraction hL₀ hL₁ hN₂_contr x)
  have hφ_fp : ∀ x : D₁, N₂ (x, φ x) = φ x := fun x ↦
    (Classical.choose_spec (existsUnique_snd_fixedPt_of_contraction hL₀ hL₁ hN₂_contr x)).1
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    have h1L : 0 < 1 - L := sub_pos.mpr hL₁
    have hbound : ∀ x : D₁, dist (φ x) (φ x₀) ≤
        dist (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀)) / (1 - L) := fun x ↦ by
      have htri : dist (φ x) (φ x₀) ≤
          dist (N₂ (x, φ x)) (N₂ (x, φ x₀)) + dist (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀)) := by
        simpa only [hφ_fp x, hφ_fp x₀] using
          dist_triangle (N₂ (x, φ x)) (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀))
      have hc := hN₂_contr x (φ x) (φ x₀)
      rw [le_div_iff₀ h1L]
      linarith
    have hsec : Continuous (fun x : D₁ ↦ dist (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀))) :=
      continuous_dist.comp
        ((hN₂_cont.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
    have hd0 : Filter.Tendsto (fun x : D₁ ↦ dist (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀)))
        (nhds x₀) (nhds 0) := by
      have hca := hsec.continuousAt (x := x₀)
      rw [ContinuousAt, dist_self] at hca
      exact hca
    have hlim_rhs : Filter.Tendsto
        (fun x : D₁ ↦ dist (N₂ (x, φ x₀)) (N₂ (x₀, φ x₀)) / (1 - L)) (nhds x₀) (nhds 0) := by
      simpa only [zero_div] using hd0.div_const (1 - L)
    have hlim_dist : Filter.Tendsto (fun x : D₁ ↦ dist (φ x) (φ x₀)) (nhds x₀) (nhds 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim_rhs
    intro ε hε
    exact hlim_dist.eventually (Iio_mem_nhds hε)
  let g : C(D₁, D₁) := ⟨fun x ↦ N₁ (x, φ x), hN₁_cont.comp (continuous_id.prodMk hφ_cont)⟩
  have hg_compact : IsCompact (closure (Set.range (fun x : D₁ ↦ (g x : Y)))) := by
    refine hN₁_compact.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, φ x), rfl⟩
  obtain ⟨x, hx⟩ :=
    TauCeti.schauderFixedPoint_closedConvex hD₁_closed hD₁_conv hD₁_ne g hg_compact
  exact ⟨(x, φ x), hx.eq, hφ_fp x⟩

end FixedPointTheorems

end Papers.arxiv_2409_09805

end

end
