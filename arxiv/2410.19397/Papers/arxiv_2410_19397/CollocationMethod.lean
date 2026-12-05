module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazbek Narbek, Samat A. Kassabek, Targyn
   Nauryz, "A collocation heat polynomials method for one-dimensional inverse Stefan problems",
   arXiv:2410.19397v1, https://arxiv.org/abs/2410.19397v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19397.StefanProblem
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Collocation Heat Polynomials Method (CHPM) and Tikhonov Regularization

Formalization of Section 3 of Orazbek Narbek, Samat A. Kassabek, and Targyn Nauryz,
*A collocation heat polynomials method for one-dimensional inverse Stefan problems*
(`arXiv:2410.19397v1`).

## Main declarations

- `Papers.arxiv_2410_19397.dirichletIntervalResidual`,
  `Papers.arxiv_2410_19397.stefanIntervalResidual`, and
  `Papers.arxiv_2410_19397.initialIntervalResidual`: subinterval-integrated boundary and initial
  residuals for a finite heat-polynomial expansion $u_N(x, t) = \sum_{n=0}^N c_n v_n(x, t; a)$.
- `Papers.arxiv_2410_19397.chpmMatrix` and `Papers.arxiv_2410_19397.chpmRhs`: the assembled
  collocation matrix $\mathbf{A}$ and right-hand side vector $\mathbf{b}$, together with closed-form
  initial-block entries (`chpmInitialMatrixEntry_eq`), fundamental-theorem Stefan right-hand side
  entries (`chpmStefanRhsEntry_eq`), and exact equivalence between $\mathbf{A} \mathbf{c} =
  \mathbf{b}$ and vanishing of all subinterval residuals (`chpmMatrix_mulVec_eq_chpmRhs_iff`).
- `Papers.arxiv_2410_19397.tikhonovMatrix`, `Papers.arxiv_2410_19397.tikhonovRhs`, and
  `Papers.arxiv_2410_19397.tikhonovFunctional`: Tikhonov regularization
  $(\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I)\mathbf{c} = \mathbf{A}^{\mathsf{T}} \mathbf{b}$,
  including symmetry (`tikhonovMatrix_transpose`), strict positive definiteness for $\beta > 0$
  (`tikhonovMatrix_posDef`), unique invertibility (`tikhonovMatrix_isUnit`), and global variational
  optimality (`tikhonov_normalEquations_iff_isMinOn`).

## Source correspondence

* `Solution_of_the_inverse_Stefan_problems_by_HPM.tex`:
  * Section 3 (collocation residuals and linear system $\mathbf{A}\mathbf{c} = \mathbf{b}$):
    `dirichletIntervalResidual`, `stefanIntervalResidual`, `initialIntervalResidual`,
    `chpmMatrix`, `chpmRhs`, `chpmInitialMatrixEntry_eq`, `chpmStefanRhsEntry_eq`,
    `chpmMatrix_mulVec_eq_chpmRhs_iff`.
  * Section 3 (Tikhonov regularization): `tikhonovMatrix`, `tikhonovRhs`, `tikhonovFunctional`,
    `tikhonovMatrix_transpose`, `dotProduct_tikhonovMatrix_mulVec`, `tikhonovMatrix_posDef`,
    `tikhonovMatrix_isUnit`, `tikhonov_normalEquations_iff_isMinOn`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2410_19397

/-! ### Section 3.1: Subinterval-Integrated Collocation Residuals -/

/-- Subinterval integral of the moving-boundary Dirichlet residual
$\int_{t_1}^{t_2} \bigl(u_N(s(t), t) - u^*\bigr)\, \mathrm{d}t$ (Section 3, line 194). -/
def dirichletIntervalResidual (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (uStar : ℝ)
    (s : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, (heatPolyApprox a N c (s t) t - uStar)

theorem dirichletIntervalResidual_def (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (uStar : ℝ)
    (s : ℝ → ℝ) (t₁ t₂ : ℝ) :
    dirichletIntervalResidual a N c uStar s t₁ t₂ =
      ∫ t in t₁..t₂, (heatPolyApprox a N c (s t) t - uStar) := by
  rw [dirichletIntervalResidual]

/-- Subinterval integral of the moving-boundary Stefan Neumann residual
$\int_{t_1}^{t_2} \bigl(-\lambda \partial_x u_N(s(t), t) - L\gamma s'(t)\bigr)\, \mathrm{d}t$
(Section 3, line 196). -/
def stefanIntervalResidual (a lam L gamma : ℝ) (N : ℕ) (c : ℕ → ℝ)
    (s : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂,
    (-lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t) - L * gamma * deriv s t)

theorem stefanIntervalResidual_def (a lam L gamma : ℝ) (N : ℕ) (c : ℕ → ℝ)
    (s : ℝ → ℝ) (t₁ t₂ : ℝ) :
    stefanIntervalResidual a lam L gamma N c s t₁ t₂ =
      ∫ t in t₁..t₂,
        (-lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t) - L * gamma * deriv s t) := by
  rw [stefanIntervalResidual]

/-- Subinterval integral of the initial-condition residual
$\int_{x_1}^{x_2} \bigl(u_N(x, 0) - f(x)\bigr)\, \mathrm{d}x$ (Section 3, line 200). -/
def initialIntervalResidual (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  ∫ x in x₁..x₂, (heatPolyApprox a N c x 0 - f x)

theorem initialIntervalResidual_def (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    initialIntervalResidual a N c f x₁ x₂ =
      ∫ x in x₁..x₂, (heatPolyApprox a N c x 0 - f x) := by
  rw [initialIntervalResidual]

/-! ### Section 3.2: Algebraic Collocation System $\mathbf{A} \mathbf{c} = \mathbf{b}$ -/

/-- Entry $(i, j)$ of the Dirichlet collocation matrix block:
$\int_{t_{i-1}}^{t_i} v_j(s(t), t; a)\, \mathrm{d}t$. -/
def chpmDirichletMatrixEntry (a : ℝ) (s : ℝ → ℝ) {M₁ : ℕ}
    (tDir : Fin (M₁ + 1) → ℝ) (i : Fin M₁) (n : ℕ) : ℝ :=
  ∫ t in (tDir i.castSucc)..(tDir i.succ), PaperLib.PDE.heatPolynomial a n (s t) t

theorem chpmDirichletMatrixEntry_def (a : ℝ) (s : ℝ → ℝ) {M₁ : ℕ}
    (tDir : Fin (M₁ + 1) → ℝ) (i : Fin M₁) (n : ℕ) :
    chpmDirichletMatrixEntry a s tDir i n =
      ∫ t in (tDir i.castSucc)..(tDir i.succ), PaperLib.PDE.heatPolynomial a n (s t) t := by
  rw [chpmDirichletMatrixEntry]

/-- Entry $i$ of the Dirichlet collocation right-hand side vector:
$\int_{t_{i-1}}^{t_i} u^*\, \mathrm{d}t = u^* (t_i - t_{i-1})$. -/
def chpmDirichletRhsEntry (uStar : ℝ) {M₁ : ℕ} (tDir : Fin (M₁ + 1) → ℝ) (i : Fin M₁) : ℝ :=
  uStar * (tDir i.succ - tDir i.castSucc)

theorem chpmDirichletRhsEntry_def (uStar : ℝ) {M₁ : ℕ} (tDir : Fin (M₁ + 1) → ℝ) (i : Fin M₁) :
    chpmDirichletRhsEntry uStar tDir i = uStar * (tDir i.succ - tDir i.castSucc) := by
  rw [chpmDirichletRhsEntry]

/-- Entry $(i, j)$ of the Stefan Neumann collocation matrix block:
$\int_{t_{i-1}}^{t_i} \bigl(-\lambda \partial_x v_j(s(t), t; a)\bigr)\, \mathrm{d}t$. -/
def chpmStefanMatrixEntry (a lam : ℝ) (s : ℝ → ℝ) {M₂ : ℕ}
    (tSte : Fin (M₂ + 1) → ℝ) (i : Fin M₂) (n : ℕ) : ℝ :=
  ∫ t in (tSte i.castSucc)..(tSte i.succ),
    -lam * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)

theorem chpmStefanMatrixEntry_def (a lam : ℝ) (s : ℝ → ℝ) {M₂ : ℕ}
    (tSte : Fin (M₂ + 1) → ℝ) (i : Fin M₂) (n : ℕ) :
    chpmStefanMatrixEntry a lam s tSte i n =
      ∫ t in (tSte i.castSucc)..(tSte i.succ),
        -lam * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t) := by
  rw [chpmStefanMatrixEntry]

/-- Entry $i$ of the Stefan Neumann collocation right-hand side vector:
$\int_{t_{i-1}}^{t_i} L\gamma s'(t)\, \mathrm{d}t$. -/
def chpmStefanRhsEntry (L gamma : ℝ) (s : ℝ → ℝ) {M₂ : ℕ}
    (tSte : Fin (M₂ + 1) → ℝ) (i : Fin M₂) : ℝ :=
  ∫ t in (tSte i.castSucc)..(tSte i.succ), L * gamma * deriv s t

theorem chpmStefanRhsEntry_def (L gamma : ℝ) (s : ℝ → ℝ) {M₂ : ℕ}
    (tSte : Fin (M₂ + 1) → ℝ) (i : Fin M₂) :
    chpmStefanRhsEntry L gamma s tSte i =
      ∫ t in (tSte i.castSucc)..(tSte i.succ), L * gamma * deriv s t := by
  rw [chpmStefanRhsEntry]

/-- Fundamental-theorem closed form for the Stefan right-hand side entry when $s \in C^1$:
$\int_{t_{i-1}}^{t_i} L\gamma s'(t)\, \mathrm{d}t = L\gamma \bigl(s(t_i) - s(t_{i-1})\bigr)$. -/
theorem chpmStefanRhsEntry_eq (L gamma : ℝ) {s : ℝ → ℝ} {M₂ : ℕ}
    (tSte : Fin (M₂ + 1) → ℝ) (i : Fin M₂)
    (hs_diff : ∀ t ∈ Set.uIcc (tSte i.castSucc) (tSte i.succ), DifferentiableAt ℝ s t)
    (hs_cont : ContinuousOn (deriv s) (Set.uIcc (tSte i.castSucc) (tSte i.succ))) :
    chpmStefanRhsEntry L gamma s tSte i =
      L * gamma * (s (tSte i.succ) - s (tSte i.castSucc)) := by
  rw [chpmStefanRhsEntry_def, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub hs_diff (hs_cont.intervalIntegrable)]

/-- Entry $(i, j)$ of the initial-condition collocation matrix block:
$\int_{x_{i-1}}^{x_i} v_j(x, 0; a)\, \mathrm{d}x$. -/
def chpmInitialMatrixEntry (a : ℝ) {Nx : ℕ}
    (xInit : Fin (Nx + 1) → ℝ) (i : Fin Nx) (n : ℕ) : ℝ :=
  ∫ x in (xInit i.castSucc)..(xInit i.succ), PaperLib.PDE.heatPolynomial a n x 0

theorem chpmInitialMatrixEntry_def (a : ℝ) {Nx : ℕ}
    (xInit : Fin (Nx + 1) → ℝ) (i : Fin Nx) (n : ℕ) :
    chpmInitialMatrixEntry a xInit i n =
      ∫ x in (xInit i.castSucc)..(xInit i.succ), PaperLib.PDE.heatPolynomial a n x 0 := by
  rw [chpmInitialMatrixEntry]

/-- Closed-form polynomial integral for the initial-condition collocation matrix entries:
$\int_{x_{i-1}}^{x_i} v_n(x, 0; a)\, \mathrm{d}x = \frac{x_i^{n+1} - x_{i-1}^{n+1}}{n + 1}$. -/
theorem chpmInitialMatrixEntry_eq (a : ℝ) {Nx : ℕ}
    (xInit : Fin (Nx + 1) → ℝ) (i : Fin Nx) (n : ℕ) :
    chpmInitialMatrixEntry a xInit i n =
      (xInit i.succ ^ (n + 1) - xInit i.castSucc ^ (n + 1)) / ((n : ℝ) + 1) := by
  rw [chpmInitialMatrixEntry_def]
  simp only [PaperLib.PDE.heatPolynomial_zero_time, integral_pow]

/-- Entry $i$ of the initial-condition collocation right-hand side vector:
$\int_{x_{i-1}}^{x_i} f(x)\, \mathrm{d}x$. -/
def chpmInitialRhsEntry (f : ℝ → ℝ) {Nx : ℕ} (xInit : Fin (Nx + 1) → ℝ) (i : Fin Nx) : ℝ :=
  ∫ x in (xInit i.castSucc)..(xInit i.succ), f x

theorem chpmInitialRhsEntry_def (f : ℝ → ℝ) {Nx : ℕ} (xInit : Fin (Nx + 1) → ℝ) (i : Fin Nx) :
    chpmInitialRhsEntry f xInit i = ∫ x in (xInit i.castSucc)..(xInit i.succ), f x := by
  rw [chpmInitialRhsEntry]

/-- Assembled collocation matrix $\mathbf{A}$ of size $(M_1 + M_2 + N_x) \times (N + 1)$
from the Section 3 algebraic system $\mathbf{A} \mathbf{c} = \mathbf{b}$. -/
def chpmMatrix (a lam : ℝ) (s : ℝ → ℝ) {M₁ M₂ Nx : ℕ} (N : ℕ)
    (tDir : Fin (M₁ + 1) → ℝ) (tSte : Fin (M₂ + 1) → ℝ) (xInit : Fin (Nx + 1) → ℝ) :
    Matrix ((Fin M₁ ⊕ Fin M₂) ⊕ Fin Nx) (Fin (N + 1)) ℝ :=
  Matrix.of fun row j ↦
    match row with
    | Sum.inl (Sum.inl i) => chpmDirichletMatrixEntry a s tDir i j.1
    | Sum.inl (Sum.inr i) => chpmStefanMatrixEntry a lam s tSte i j.1
    | Sum.inr i => chpmInitialMatrixEntry a xInit i j.1

/-- Assembled collocation right-hand side vector $\mathbf{b}$ of length $M_1 + M_2 + N_x$
from the Section 3 algebraic system $\mathbf{A} \mathbf{c} = \mathbf{b}$. -/
def chpmRhs (L gamma uStar : ℝ) (s f : ℝ → ℝ) {M₁ M₂ Nx : ℕ}
    (tDir : Fin (M₁ + 1) → ℝ) (tSte : Fin (M₂ + 1) → ℝ) (xInit : Fin (Nx + 1) → ℝ) :
    ((Fin M₁ ⊕ Fin M₂) ⊕ Fin Nx) → ℝ :=
  fun row ↦
    match row with
    | Sum.inl (Sum.inl i) => chpmDirichletRhsEntry uStar tDir i
    | Sum.inl (Sum.inr i) => chpmStefanRhsEntry L gamma s tSte i
    | Sum.inr i => chpmInitialRhsEntry f xInit i

private theorem deriv_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : ∀ n ∈ Finset.range (N + 1), DifferentiableAt ℝ (f n) x) :
    deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1), f n y) x =
      ∑ n ∈ Finset.range (N + 1), deriv (f n) x := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hk : ∀ n ∈ Finset.range (k + 1), DifferentiableAt ℝ (f n) x :=
      fun n hn ↦ hf n (Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ n ∈ Finset.range (k + 1), f n y) x :=
      DifferentiableAt.fun_sum hk
    have hlast_diff : DifferentiableAt ℝ (f (k + 1)) x :=
      hf (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    have hfun : (fun y ↦ ∑ n ∈ Finset.range (k + 1 + 1), f n y) =
        fun y ↦ (∑ n ∈ Finset.range (k + 1), f n y) + f (k + 1) y :=
      funext fun y ↦ Finset.sum_range_succ (fun n ↦ f n y) (k + 1)
    rw [hfun, deriv_fun_add hsum_diff hlast_diff, ih hk,
      Finset.sum_range_succ (fun n ↦ deriv (f n) x) (k + 1)]

private theorem intervalIntegrable_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable (f n) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.range (N + 1), f n t) MeasureTheory.volume a b := by
  induction N with
  | zero => simpa using hf 0 (Finset.mem_range.mpr zero_lt_one)
  | succ k ih =>
    have hk : ∀ n ∈ Finset.range (k + 1), IntervalIntegrable (f n) MeasureTheory.volume a b :=
      fun n hn ↦ hf n (Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
    have hlast_int : IntervalIntegrable (f (k + 1)) MeasureTheory.volume a b :=
      hf (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    have hfun : (fun t ↦ ∑ n ∈ Finset.range (k + 1 + 1), f n t) =
        fun t ↦ (∑ n ∈ Finset.range (k + 1), f n t) + f (k + 1) t :=
      funext fun t ↦ Finset.sum_range_succ (fun n ↦ f n t) (k + 1)
    rw [hfun]
    exact (ih hk).add hlast_int

private theorem intervalIntegral_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable (f n) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ n ∈ Finset.range (N + 1), f n t) =
      ∑ n ∈ Finset.range (N + 1), ∫ t in a..b, f n t := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hk : ∀ n ∈ Finset.range (k + 1), IntervalIntegrable (f n) MeasureTheory.volume a b :=
      fun n hn ↦ hf n (Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
    have hlast_int : IntervalIntegrable (f (k + 1)) MeasureTheory.volume a b :=
      hf (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    have hfun : (fun t ↦ ∑ n ∈ Finset.range (k + 1 + 1), f n t) =
        fun t ↦ (∑ n ∈ Finset.range (k + 1), f n t) + f (k + 1) t :=
      funext fun t ↦ Finset.sum_range_succ (fun n ↦ f n t) (k + 1)
    rw [hfun, intervalIntegral.integral_add (intervalIntegrable_sum_range hk) hlast_int, ih hk,
      Finset.sum_range_succ (fun n ↦ ∫ t in a..b, f n t) (k + 1)]

/-- **Algebraic equivalence of the CHPM linear system**: when the basis functions and boundary
data are integrable on each collocation subinterval, the matrix equation $\mathbf{A} \mathbf{c}
= \mathbf{b}$ holds if and only if all $M_1$ Dirichlet subinterval residuals, all $M_2$ Stefan
subinterval residuals, and all $N_x$ initial-condition subinterval residuals vanish. -/
theorem chpmMatrix_mulVec_eq_chpmRhs_iff
    {a lam L gamma uStar : ℝ} {s f : ℝ → ℝ} {M₁ M₂ Nx : ℕ} {N : ℕ}
    {tDir : Fin (M₁ + 1) → ℝ} {tSte : Fin (M₂ + 1) → ℝ} {xInit : Fin (Nx + 1) → ℝ}
    {c : ℕ → ℝ}
    (hs_cont : Continuous s) (hf_int : ∀ i : Fin Nx, IntervalIntegrable f MeasureTheory.volume
      (xInit i.castSucc) (xInit i.succ))
    (hs'_int : ∀ i : Fin M₂, IntervalIntegrable (deriv s) MeasureTheory.volume
      (tSte i.castSucc) (tSte i.succ)) :
    (chpmMatrix a lam s N tDir tSte xInit *ᵥ fun j : Fin (N + 1) ↦ c j.1) =
        chpmRhs L gamma uStar s f tDir tSte xInit ↔
      (∀ i : Fin M₁, dirichletIntervalResidual a N c uStar s (tDir i.castSucc) (tDir i.succ) = 0) ∧
      (∀ i : Fin M₂,
        stefanIntervalResidual a lam L gamma N c s (tSte i.castSucc) (tSte i.succ) = 0) ∧
      (∀ i : Fin Nx, initialIntervalResidual a N c f (xInit i.castSucc) (xInit i.succ) = 0) := by
  rw [funext_iff]
  simp only [Sum.forall, Matrix.mulVec, dotProduct, chpmMatrix, chpmRhs, Matrix.of_apply]
  have h_fin_dir : ∀ i : Fin M₁,
      (∑ x : Fin (N + 1), chpmDirichletMatrixEntry a s tDir i x.1 * c x.1) =
        ∑ n ∈ Finset.range (N + 1), chpmDirichletMatrixEntry a s tDir i n * c n :=
    fun i ↦ Fin.sum_univ_eq_sum_range (fun n ↦ chpmDirichletMatrixEntry a s tDir i n * c n) (N + 1)
  have h_fin_ste : ∀ i : Fin M₂,
      (∑ x : Fin (N + 1), chpmStefanMatrixEntry a lam s tSte i x.1 * c x.1) =
        ∑ n ∈ Finset.range (N + 1), chpmStefanMatrixEntry a lam s tSte i n * c n :=
    fun i ↦ Fin.sum_univ_eq_sum_range (fun n ↦ chpmStefanMatrixEntry a lam s tSte i n * c n) (N + 1)
  have h_fin_ini : ∀ i : Fin Nx,
      (∑ x : Fin (N + 1), chpmInitialMatrixEntry a xInit i x.1 * c x.1) =
        ∑ n ∈ Finset.range (N + 1), chpmInitialMatrixEntry a xInit i n * c n :=
    fun i ↦ Fin.sum_univ_eq_sum_range (fun n ↦ chpmInitialMatrixEntry a xInit i n * c n) (N + 1)
  simp only [h_fin_dir, h_fin_ste, h_fin_ini]
  refine ⟨fun ⟨⟨hD, hS⟩, hI⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hD, hS, hI⟩ ↦ ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩⟩
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun t ↦ c n * PaperLib.PDE.heatPolynomial a n (s t) t) MeasureTheory.volume
        (tDir i.castSucc) (tDir i.succ) := fun n _ ↦
      (((PaperLib.PDE.contDiff_heatPolynomial a n).continuous.comp
        (hs_cont.prodMk continuous_id)).intervalIntegrable (tDir i.castSucc)
          (tDir i.succ)).const_mul (c n)
    rw [dirichletIntervalResidual_def, intervalIntegral.integral_sub
      (by simpa [heatPolyApprox_apply] using intervalIntegrable_sum_range h_int)
      intervalIntegrable_const]
    have hsum : (∫ t in (tDir i.castSucc)..(tDir i.succ), heatPolyApprox a N c (s t) t) =
        ∑ n ∈ Finset.range (N + 1),
          chpmDirichletMatrixEntry a s tDir i n * c n := by
      simp_rw [heatPolyApprox_apply]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmDirichletMatrixEntry_def, intervalIntegral.integral_const_mul, mul_comm]
    rw [hsum, hD i, chpmDirichletRhsEntry_def, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm, sub_self]
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun t ↦ -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)))
        MeasureTheory.volume (tSte i.castSucc) (tSte i.succ) := fun n _ ↦ by
      have hc : Continuous (fun t ↦
          deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)) := by
        cases n with
        | zero =>
          simp only [PaperLib.PDE.deriv_space_heatPolynomial_zero]
          exact continuous_const
        | succ m =>
          simp only [PaperLib.PDE.deriv_space_heatPolynomial_succ]
          exact continuous_const.mul ((PaperLib.PDE.contDiff_heatPolynomial a m).continuous.comp
            (hs_cont.prodMk continuous_id))
      exact ((hc.intervalIntegrable (tSte i.castSucc) (tSte i.succ)).const_mul (c n)).const_mul
        (-lam)
    have hderiv : ∀ t : ℝ, -lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t) =
        ∑ n ∈ Finset.range (N + 1),
          -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)) := fun t ↦ by
      simp_rw [heatPolyApprox_apply]
      have hd : deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1),
          c n * PaperLib.PDE.heatPolynomial a n y t) (s t) =
          ∑ n ∈ Finset.range (N + 1),
            c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t) := by
        rw [deriv_sum_range]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact deriv_const_mul (c n)
            ((PaperLib.PDE.contDiff_heatPolynomial a n).differentiable (by simp) |>.comp
              (differentiable_id.prodMk (differentiable_const t)) |>.differentiableAt)
        · intro n _
          exact ((PaperLib.PDE.contDiff_heatPolynomial a n).differentiable (by simp) |>.comp
            (differentiable_id.prodMk (differentiable_const t)) |>.differentiableAt).const_mul _
      rw [hd, Finset.mul_sum]
    rw [stefanIntervalResidual_def, intervalIntegral.integral_sub
      (by simp_rw [hderiv]; exact intervalIntegrable_sum_range h_int)
      ((hs'_int i).const_mul (L * gamma))]
    have hsum : (∫ t in (tSte i.castSucc)..(tSte i.succ),
        -lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t)) =
        ∑ n ∈ Finset.range (N + 1), chpmStefanMatrixEntry a lam s tSte i n * c n := by
      simp_rw [hderiv]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmStefanMatrixEntry_def]
      have hpull : (∫ t in (tSte i.castSucc)..(tSte i.succ),
          -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t))) =
          c n * ∫ t in (tSte i.castSucc)..(tSte i.succ),
            -lam * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hpull, mul_comm]
    rw [hsum, hS i, chpmStefanRhsEntry_def, sub_self]
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun x ↦ c n * PaperLib.PDE.heatPolynomial a n x 0) MeasureTheory.volume
        (xInit i.castSucc) (xInit i.succ) := fun n _ ↦
      (((PaperLib.PDE.contDiff_heatPolynomial a n).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable (xInit i.castSucc)
          (xInit i.succ)).const_mul (c n)
    rw [initialIntervalResidual_def, intervalIntegral.integral_sub
      (by simpa [heatPolyApprox_apply] using intervalIntegrable_sum_range h_int) (hf_int i)]
    have hsum : (∫ x in (xInit i.castSucc)..(xInit i.succ), heatPolyApprox a N c x 0) =
        ∑ n ∈ Finset.range (N + 1), chpmInitialMatrixEntry a xInit i n * c n := by
      simp_rw [heatPolyApprox_apply]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmInitialMatrixEntry_def, intervalIntegral.integral_const_mul, mul_comm]
    rw [hsum, hI i, chpmInitialRhsEntry_def, sub_self]
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun t ↦ c n * PaperLib.PDE.heatPolynomial a n (s t) t) MeasureTheory.volume
        (tDir i.castSucc) (tDir i.succ) := fun n _ ↦
      (((PaperLib.PDE.contDiff_heatPolynomial a n).continuous.comp
        (hs_cont.prodMk continuous_id)).intervalIntegrable (tDir i.castSucc)
          (tDir i.succ)).const_mul (c n)
    have h0 := hD i
    rw [dirichletIntervalResidual_def, intervalIntegral.integral_sub
      (by simpa [heatPolyApprox_apply] using intervalIntegrable_sum_range h_int)
      intervalIntegrable_const, sub_eq_zero] at h0
    have hsum : (∫ t in (tDir i.castSucc)..(tDir i.succ), heatPolyApprox a N c (s t) t) =
        ∑ n ∈ Finset.range (N + 1), chpmDirichletMatrixEntry a s tDir i n * c n := by
      simp_rw [heatPolyApprox_apply]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmDirichletMatrixEntry_def, intervalIntegral.integral_const_mul, mul_comm]
    rw [← hsum, h0, chpmDirichletRhsEntry_def, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun t ↦ -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)))
        MeasureTheory.volume (tSte i.castSucc) (tSte i.succ) := fun n _ ↦ by
      have hc : Continuous (fun t ↦
          deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)) := by
        cases n with
        | zero =>
          simp only [PaperLib.PDE.deriv_space_heatPolynomial_zero]
          exact continuous_const
        | succ m =>
          simp only [PaperLib.PDE.deriv_space_heatPolynomial_succ]
          exact continuous_const.mul ((PaperLib.PDE.contDiff_heatPolynomial a m).continuous.comp
            (hs_cont.prodMk continuous_id))
      exact ((hc.intervalIntegrable (tSte i.castSucc) (tSte i.succ)).const_mul (c n)).const_mul
        (-lam)
    have hderiv : ∀ t : ℝ, -lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t) =
        ∑ n ∈ Finset.range (N + 1),
          -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t)) := fun t ↦ by
      simp_rw [heatPolyApprox_apply]
      have hd : deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1),
          c n * PaperLib.PDE.heatPolynomial a n y t) (s t) =
          ∑ n ∈ Finset.range (N + 1),
            c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t) := by
        rw [deriv_sum_range]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact deriv_const_mul (c n)
            ((PaperLib.PDE.contDiff_heatPolynomial a n).differentiable (by simp) |>.comp
              (differentiable_id.prodMk (differentiable_const t)) |>.differentiableAt)
        · intro n _
          exact ((PaperLib.PDE.contDiff_heatPolynomial a n).differentiable (by simp) |>.comp
            (differentiable_id.prodMk (differentiable_const t)) |>.differentiableAt).const_mul _
      rw [hd, Finset.mul_sum]
    have h0 := hS i
    rw [stefanIntervalResidual_def, intervalIntegral.integral_sub
      (by simp_rw [hderiv]; exact intervalIntegrable_sum_range h_int)
      ((hs'_int i).const_mul (L * gamma)), sub_eq_zero] at h0
    have hsum : (∫ t in (tSte i.castSucc)..(tSte i.succ),
        -lam * deriv (fun y ↦ heatPolyApprox a N c y t) (s t)) =
        ∑ n ∈ Finset.range (N + 1), chpmStefanMatrixEntry a lam s tSte i n * c n := by
      simp_rw [hderiv]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmStefanMatrixEntry_def]
      have hpull : (∫ t in (tSte i.castSucc)..(tSte i.succ),
          -lam * (c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t))) =
          c n * ∫ t in (tSte i.castSucc)..(tSte i.succ),
            -lam * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y t) (s t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hpull, mul_comm]
    rw [← hsum, h0, chpmStefanRhsEntry_def]
  · have h_int : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun x ↦ c n * PaperLib.PDE.heatPolynomial a n x 0) MeasureTheory.volume
        (xInit i.castSucc) (xInit i.succ) := fun n _ ↦
      (((PaperLib.PDE.contDiff_heatPolynomial a n).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable (xInit i.castSucc)
          (xInit i.succ)).const_mul (c n)
    have h0 := hI i
    rw [initialIntervalResidual_def, intervalIntegral.integral_sub
      (by simpa [heatPolyApprox_apply] using intervalIntegrable_sum_range h_int) (hf_int i),
      sub_eq_zero] at h0
    have hsum : (∫ x in (xInit i.castSucc)..(xInit i.succ), heatPolyApprox a N c x 0) =
        ∑ n ∈ Finset.range (N + 1), chpmInitialMatrixEntry a xInit i n * c n := by
      simp_rw [heatPolyApprox_apply]
      rw [intervalIntegral_sum_range h_int]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chpmInitialMatrixEntry_def, intervalIntegral.integral_const_mul, mul_comm]
    rw [← hsum, h0, chpmInitialRhsEntry_def]

/-! ### Section 3.3: Tikhonov Regularization
$(\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I) \mathbf{c} = \mathbf{A}^{\mathsf{T}} \mathbf{b}$ -/

section Tikhonov

variable {m n : Type*} [Fintype m]

/-- The Tikhonov-regularized normal matrix $\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I$
with regularization parameter $\beta \in \mathbb{R}$ (Section 3, line 211). -/
def tikhonovMatrix [DecidableEq n] (A : Matrix m n ℝ) (β : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + β • (1 : Matrix n n ℝ)

theorem tikhonovMatrix_def [DecidableEq n] (A : Matrix m n ℝ) (β : ℝ) :
    tikhonovMatrix A β = Aᵀ * A + β • (1 : Matrix n n ℝ) := by
  rw [tikhonovMatrix]

/-- The Tikhonov normal right-hand side vector $\mathbf{A}^{\mathsf{T}} \mathbf{b}$. -/
def tikhonovRhs (A : Matrix m n ℝ) (b : m → ℝ) : n → ℝ :=
  Aᵀ *ᵥ b

theorem tikhonovRhs_def (A : Matrix m n ℝ) (b : m → ℝ) :
    tikhonovRhs A b = Aᵀ *ᵥ b := by
  rw [tikhonovRhs]

/-- The Tikhonov variational objective functional
$J_\beta(\mathbf{c}) = \|\mathbf{A}\mathbf{c} - \mathbf{b}\|_2^2 + \beta \|\mathbf{c}\|_2^2$. -/
def tikhonovFunctional [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) (c : n → ℝ) : ℝ :=
  (∑ i : m, ((A *ᵥ c) i - b i) ^ 2) + β * ∑ j : n, (c j) ^ 2

theorem tikhonovFunctional_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) (c : n → ℝ) :
    tikhonovFunctional A b β c =
      (∑ i : m, ((A *ᵥ c) i - b i) ^ 2) + β * ∑ j : n, (c j) ^ 2 := by
  rw [tikhonovFunctional]

/-- Symmetry of the Tikhonov normal matrix
$(\mathbf{A}^{\mathsf{T}}\mathbf{A} + \beta I)^{\mathsf{T}}
= \mathbf{A}^{\mathsf{T}}\mathbf{A} + \beta I$. -/
theorem tikhonovMatrix_transpose [DecidableEq n] (A : Matrix m n ℝ) (β : ℝ) :
    (tikhonovMatrix A β)ᵀ = tikhonovMatrix A β := by
  simp [tikhonovMatrix_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]

/-- Quadratic form identity for the Tikhonov normal matrix:
$\mathbf{v}^{\mathsf{T}} (\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I) \mathbf{v}
= \|\mathbf{A}\mathbf{v}\|_2^2 + \beta \|\mathbf{v}\|_2^2$. -/
theorem dotProduct_tikhonovMatrix_mulVec [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (β : ℝ) (v : n → ℝ) :
    dotProduct v (tikhonovMatrix A β *ᵥ v) =
      (∑ i : m, ((A *ᵥ v) i) ^ 2) + β * ∑ j : n, (v j) ^ 2 := by
  rw [tikhonovMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v), Matrix.vecMul_transpose]
  simp only [dotProduct, sq, smul_eq_mul]

/-- **Strict positive definiteness of Tikhonov regularization**: for every matrix $\mathbf{A}$,
every $\beta > 0$, and every nonzero vector $\mathbf{v} \neq 0$,
$\mathbf{v}^{\mathsf{T}} (\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I) \mathbf{v} > 0$. -/
theorem tikhonovMatrix_posDef [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {β : ℝ} (hβ : 0 < β) {v : n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (tikhonovMatrix A β *ᵥ v) := by
  rw [dotProduct_tikhonovMatrix_mulVec]
  have h1 : 0 ≤ ∑ i : m, ((A *ᵥ v) i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 < ∑ j : n, (v j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  linarith [mul_pos hβ h2]

/-- **Unique invertibility of the Tikhonov regularized system**: for any matrix $\mathbf{A}$
(even rectangular or singular) and any $\beta > 0$, $\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I$
is an invertible unit in `Matrix n n ℝ`. -/
theorem tikhonovMatrix_isUnit [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {β : ℝ} (hβ : 0 < β) :
    IsUnit (tikhonovMatrix A β) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := tikhonovMatrix_posDef A hβ hv_ne
  rw [hv_ker, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Variational optimality of the Tikhonov normal equations**: for $\beta \ge 0$, a coefficient
vector $\mathbf{c}$ satisfies $(\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I)\mathbf{c} =
\mathbf{A}^{\mathsf{T}} \mathbf{b}$ if and only if $\mathbf{c}$ minimizes the Tikhonov functional
$J_\beta(\mathbf{w}) = \|\mathbf{A}\mathbf{w} - \mathbf{b}\|_2^2 + \beta \|\mathbf{w}\|_2^2$
over all $\mathbf{w} \in \mathbb{R}^n$. -/
theorem tikhonov_normalEquations_iff_isMinOn [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {β : ℝ} (hβ : 0 ≤ β) (c : n → ℝ) :
    tikhonovMatrix A β *ᵥ c = tikhonovRhs A b ↔
      ∀ w : n → ℝ, tikhonovFunctional A b β c ≤ tikhonovFunctional A b β w := by
  have h_expand : ∀ d : n → ℝ,
      tikhonovFunctional A b β (c + d) - tikhonovFunctional A b β c =
        2 * dotProduct d (tikhonovMatrix A β *ᵥ c - tikhonovRhs A b) +
          dotProduct d (tikhonovMatrix A β *ᵥ d) := fun d ↦ by
    rw [tikhonovFunctional_def, tikhonovFunctional_def, dotProduct_tikhonovMatrix_mulVec]
    have hAd : A *ᵥ (c + d) = A *ᵥ c + A *ᵥ d := Matrix.mulVec_add A c d
    have hdot : dotProduct d (tikhonovMatrix A β *ᵥ c - tikhonovRhs A b) =
        (∑ i : m, (A *ᵥ d) i * ((A *ᵥ c) i - b i)) + β * ∑ j : n, d j * c j := by
      rw [tikhonovMatrix_def, tikhonovRhs_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, add_sub_assoc, dotProduct_add,
        Matrix.dotProduct_mulVec d Aᵀ (A *ᵥ c), Matrix.vecMul_transpose, dotProduct_sub,
        Matrix.dotProduct_mulVec d Aᵀ b, Matrix.vecMul_transpose, dotProduct_smul]
      simp only [dotProduct, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hAd, hdot]
    simp only [Pi.add_apply, Finset.mul_sum]
    have hm_diff : (∑ i : m, ((A *ᵥ c) i + (A *ᵥ d) i - b i) ^ 2) -
        (∑ i : m, ((A *ᵥ c) i - b i) ^ 2) =
        (2 * ∑ i : m, (A *ᵥ d) i * ((A *ᵥ c) i - b i)) + ∑ i : m, ((A *ᵥ d) i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hn_diff : (∑ j : n, β * (c j + d j) ^ 2) - (∑ j : n, β * (c j) ^ 2) =
        (2 * ∑ j : n, β * (d j * c j)) + ∑ j : n, β * (d j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hm_diff, hn_diff]
  refine ⟨fun heq w ↦ ?_, fun hmin ↦ ?_⟩
  · have hw : w = c + (w - c) := (add_sub_cancel c w).symm
    rw [hw]
    have hdiff := h_expand (w - c)
    rw [heq, sub_self, dotProduct_zero, mul_zero, zero_add,
      dotProduct_tikhonovMatrix_mulVec] at hdiff
    have hnonneg : 0 ≤ (∑ i : m, ((A *ᵥ (w - c)) i) ^ 2) + β * ∑ j : n, ((w - c) j) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    linarith
  · ext j₀
    by_contra hne
    set r : n → ℝ := tikhonovMatrix A β *ᵥ c - tikhonovRhs A b
    have hr_j₀ : r j₀ ≠ 0 := sub_ne_zero.mpr hne
    have hr_ne : r ≠ 0 := fun h0 ↦ hr_j₀ (by simp [h0])
    have hrr_pos : 0 < dotProduct r r := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hr_j₀⟩
    set Q : ℝ := dotProduct r (tikhonovMatrix A β *ᵥ r)
    have hQ_nonneg : 0 ≤ Q := by
      dsimp [Q]; rw [dotProduct_tikhonovMatrix_mulVec]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    set t : ℝ := -(dotProduct r r) / (Q + 1)
    have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hrr_pos) (by linarith)
    have hdiff := h_expand (t • r)
    have hlin : dotProduct (t • r) r = t * dotProduct r r := smul_dotProduct t r r
    have hquad : dotProduct (t • r) (tikhonovMatrix A β *ᵥ (t • r)) = t ^ 2 * Q := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hlin, hquad] at hdiff
    have hle : 0 ≤ t * (2 * dotProduct r r + t * Q) := by
      have := hmin (c + t • r)
      linarith
    have h_eq : t * (Q + 1) = -dotProduct r r := div_mul_cancel₀ _ (by linarith)
    have hpos_inner : 0 < 2 * dotProduct r r + t * Q := by linarith
    linarith [mul_neg_of_neg_of_pos ht_neg hpos_inner]

end Tikhonov

end Papers.arxiv_2410_19397
