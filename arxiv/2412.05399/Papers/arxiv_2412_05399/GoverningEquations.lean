module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Equations, Characteristic Diagonalization, and Spatial $L^2$ Estimates

Formalization of the PDE definitions, characteristic diagonalization, and spatial
$L^2([0, L]; \mathbb{R}^2)$ norm and operator-norm inequalities from Section 3 (Governing
Equations, `main.tex`) of Brittany A. Erickson,
*Approximating Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference
Operators* (`arXiv:2412.05399v3`, 2025-08-12).

## Main declarations

- `Papers.«arxiv-2412.05399».diagSpeedMat` and entry/symmetry lemmas.
- `Papers.«arxiv-2412.05399».IsPhysicalHyperbolicSol`,
  `Papers.«arxiv-2412.05399».IsCharHyperbolicSol`, `Papers.«arxiv-2412.05399».CharBCHolds`,
  `Papers.«arxiv-2412.05399».CharICHolds`.
- `Papers.«arxiv-2412.05399».isCharHyperbolicSol_of_physical`,
  `Papers.«arxiv-2412.05399».isCharHyperbolicSol_of_physical_inv`.
- `Papers.«arxiv-2412.05399».l2Inner`, `Papers.«arxiv-2412.05399».l2Norm`,
  `Papers.«arxiv-2412.05399».charEnergy`, `Papers.«arxiv-2412.05399».l2OpNorm`,
  `Papers.«arxiv-2412.05399».abs_l2Inner_le`,
  `Papers.«arxiv-2412.05399».l2Norm_mulVec_le_l2OpNorm`,
  `Papers.«arxiv-2412.05399».abs_l2Inner_mulVec_le`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:main}`):
  - Physical hyperbolic PDE (`\eqref{eqn: physical}`): `IsPhysicalHyperbolicSol`.
  - Characteristic diagonalization (`\eqref{eqn: char}`):
    `diagSpeedMat`, `IsCharHyperbolicSol`, `isCharHyperbolicSol_of_physical`.
  - Characteristic boundary and initial conditions (`\eqref{eqn: char_bc}`,
    `\eqref{eqn: char_ic}`): `CharBCHolds`, `CharICHolds`.
  - $L^2$ inner product, norm, energy, and operator norm:
    `l2Inner`, `l2Norm`, `charEnergy`, `l2OpNorm`, `abs_l2Inner_le`, `l2Norm_mulVec_le_l2OpNorm`,
    `abs_l2Inner_mulVec_le`.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set Filter
open scoped Topology Matrix

/-! ### Characteristic Wave-Speed Matrix -/

section DiagSpeedMat

/-- Characteristic wave-speed diagonal matrix $\Lambda(x) = \mathrm{diag}(-\bar{c}(x), \bar{c}(x))$
for a $2 \times 2$ hyperbolic system with wave speed $\bar{c}(x)$. -/
def diagSpeedMat (cBar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-(cBar x), cBar x]

theorem diagSpeedMat_def (cBar : ℝ → ℝ) (x : ℝ) :
    diagSpeedMat cBar x = Matrix.diagonal ![-(cBar x), cBar x] := by rfl

@[simp, grind =]
theorem diagSpeedMat_apply_zero_zero (cBar : ℝ → ℝ) (x : ℝ) :
    diagSpeedMat cBar x 0 0 = -(cBar x) := by
  simp [diagSpeedMat_def]

@[simp, grind =]
theorem diagSpeedMat_apply_zero_one (cBar : ℝ → ℝ) (x : ℝ) :
    diagSpeedMat cBar x 0 1 = 0 := by
  simp [diagSpeedMat_def]

@[simp, grind =]
theorem diagSpeedMat_apply_one_zero (cBar : ℝ → ℝ) (x : ℝ) :
    diagSpeedMat cBar x 1 0 = 0 := by
  simp [diagSpeedMat_def]

@[simp, grind =]
theorem diagSpeedMat_apply_one_one (cBar : ℝ → ℝ) (x : ℝ) :
    diagSpeedMat cBar x 1 1 = cBar x := by
  simp [diagSpeedMat_def]

/-- Component evaluation of `diagSpeedMat cBar x *ᵥ v` at index `0`. -/
@[simp, grind =]
theorem diagSpeedMat_mulVec_zero (cBar : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℝ) :
    (diagSpeedMat cBar x *ᵥ v) 0 = -(cBar x) * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Component evaluation of `diagSpeedMat cBar x *ᵥ v` at index `1`. -/
@[simp, grind =]
theorem diagSpeedMat_mulVec_one (cBar : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℝ) :
    (diagSpeedMat cBar x *ᵥ v) 1 = cBar x * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Symmetry of `diagSpeedMat`:
`u ⬝ᵥ (diagSpeedMat cBar x *ᵥ v) = (diagSpeedMat cBar x *ᵥ u) ⬝ᵥ v`. -/
theorem dotProduct_diagSpeedMat_mulVec (cBar : ℝ → ℝ) (x : ℝ) (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (diagSpeedMat cBar x *ᵥ v) = (diagSpeedMat cBar x *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, diagSpeedMat_mulVec_zero,
    diagSpeedMat_mulVec_one]
  ring

end DiagSpeedMat

/-! ### Hyperbolic PDE, Boundary, and Initial Condition Predicates -/

section PDEPredicates

/-- Classical solution predicate on $[0, L] \times [0, \infty)$ for the physical $2 \times 2$
hyperbolic system $U_t + A(x) U_x = B(x) U + F(x, t)$. -/
def IsPhysicalHyperbolicSol (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → ℝ → Fin 2 → ℝ)
    (L : ℝ) (U : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Ut Ux,
    HasDerivAt (fun τ ↦ U x τ) Ut t ∧
      HasDerivAt (fun ξ ↦ U ξ t) Ux x ∧
      Ut + A x *ᵥ Ux = B x *ᵥ U x t + F x t

theorem isPhysicalHyperbolicSol_def (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ → ℝ → Fin 2 → ℝ) (L : ℝ) (U : ℝ → ℝ → Fin 2 → ℝ) :
    IsPhysicalHyperbolicSol A B F L U =
      ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Ut Ux,
        HasDerivAt (fun τ ↦ U x τ) Ut t ∧
          HasDerivAt (fun ξ ↦ U ξ t) Ux x ∧
          Ut + A x *ᵥ Ux = B x *ᵥ U x t + F x t := by rfl

@[grind =]
theorem isPhysicalHyperbolicSol_iff (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ → ℝ → Fin 2 → ℝ) (L : ℝ) (U : ℝ → ℝ → Fin 2 → ℝ) :
    IsPhysicalHyperbolicSol A B F L U ↔
      ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Ut Ux,
        HasDerivAt (fun τ ↦ U x τ) Ut t ∧
          HasDerivAt (fun ξ ↦ U ξ t) Ux x ∧
          Ut + A x *ᵥ Ux = B x *ᵥ U x t + F x t := Iff.rfl

/-- Classical solution predicate on $[0, L] \times [0, \infty)$ for the diagonalized
characteristic hyperbolic system $W_t + \Lambda(x) W_x = \tilde{B}(x) W + \tilde{F}(x, t)$, where
$\Lambda(x) = \mathrm{diag}(-\bar{c}(x), \bar{c}(x))$. -/
def IsCharHyperbolicSol (cBar : ℝ → ℝ) (Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Ftilde : ℝ → ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Wt Wx,
    HasDerivAt (fun τ ↦ W x τ) Wt t ∧
      HasDerivAt (fun ξ ↦ W ξ t) Wx x ∧
      Wt + diagSpeedMat cBar x *ᵥ Wx = Btilde x *ᵥ W x t + Ftilde x t

theorem isCharHyperbolicSol_def (cBar : ℝ → ℝ) (Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Ftilde : ℝ → ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    IsCharHyperbolicSol cBar Btilde Ftilde L W =
      ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Wt Wx,
        HasDerivAt (fun τ ↦ W x τ) Wt t ∧
          HasDerivAt (fun ξ ↦ W ξ t) Wx x ∧
          Wt + diagSpeedMat cBar x *ᵥ Wx = Btilde x *ᵥ W x t + Ftilde x t := by rfl

@[grind =]
theorem isCharHyperbolicSol_iff (cBar : ℝ → ℝ) (Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Ftilde : ℝ → ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    IsCharHyperbolicSol cBar Btilde Ftilde L W ↔
      ∀ x ∈ Icc 0 L, ∀ t ∈ Ici 0, ∃ Wt Wx,
        HasDerivAt (fun τ ↦ W x τ) Wt t ∧
          HasDerivAt (fun ξ ↦ W ξ t) Wx x ∧
          Wt + diagSpeedMat cBar x *ᵥ Wx = Btilde x *ᵥ W x t + Ftilde x t := Iff.rfl

/-- Characteristic boundary conditions $w_2(0, t) = R_0 w_1(0, t) + h_0(t)$ and
$w_1(L, t) = R_L w_2(L, t) + h_L(t)$ for all $t \ge 0$, where index `0` is $w_1$ and index `1`
is $w_2$. -/
def CharBCHolds (R₀ R_L : ℝ) (h₀ hL : ℝ → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t ∈ Ici 0, W 0 t 1 = R₀ * W 0 t 0 + h₀ t ∧ W L t 0 = R_L * W L t 1 + hL t

theorem charBCHolds_def (R₀ R_L : ℝ) (h₀ hL : ℝ → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    CharBCHolds R₀ R_L h₀ hL L W =
      ∀ t ∈ Ici 0, W 0 t 1 = R₀ * W 0 t 0 + h₀ t ∧ W L t 0 = R_L * W L t 1 + hL t := by rfl

@[grind =]
theorem charBCHolds_iff (R₀ R_L : ℝ) (h₀ hL : ℝ → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    CharBCHolds R₀ R_L h₀ hL L W ↔
      ∀ t ∈ Ici 0, W 0 t 1 = R₀ * W 0 t 0 + h₀ t ∧ W L t 0 = R_L * W L t 1 + hL t := Iff.rfl

/-- Initial condition $W(x, 0) = f(x)$ for all $x \in [0, L]$. -/
def CharICHolds (f : ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, W x 0 = f x

theorem charICHolds_def (f : ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    CharICHolds f L W = ∀ x ∈ Icc 0 L, W x 0 = f x := by rfl

@[grind =]
theorem charICHolds_iff (f : ℝ → Fin 2 → ℝ) (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    CharICHolds f L W ↔ ∀ x ∈ Icc 0 L, W x 0 = f x := Iff.rfl

end PDEPredicates

/-! ### Diagonalization to Characteristic Variables -/

section Diagonalization

/-- Entrywise characterization of `HasDerivAt` for `2 × 2` real matrix functions. -/
theorem hasDerivAt_matrix_iff {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i j, HasDerivAt (fun ξ ↦ f ξ i j) (f' i j) x := by
  simp only [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have h1 :
      (fun x' ↦ f x' - f x - (ContinuousLinearMap.toSpanSingleton ℝ f') (x' - x)) =o[ℝ; 𝓝 x]
        (fun x' ↦ x' - x) ↔
      (fun x' (i j : Fin 2) ↦ f x' i j - f x i j - (x' - x) * f' i j) =o[ℝ; 𝓝 x]
        (fun x' ↦ x' - x) := Iff.rfl
  rw [h1, Asymptotics.isLittleOTVS_pi]
  refine forall_congr' fun i ↦ ?_
  rw [Asymptotics.isLittleOTVS_pi]
  rfl

/-- Derivative of `diagSpeedMat cBar` from the derivative of `cBar`. -/
theorem hasDerivAt_diagSpeedMat {cBar : ℝ → ℝ} {c' x : ℝ} (hc : HasDerivAt cBar c' x) :
    HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (diagSpeedMat (fun _ ↦ c') x) x := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using hc.fun_neg
  · simpa using hasDerivAt_const x (0 : ℝ)
  · simpa using hasDerivAt_const x (0 : ℝ)
  · simpa using hc

/-- Product rule for `M ξ *ᵥ u ξ`. -/
theorem hasDerivAt_matrix_mulVec {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ → Fin 2 → ℝ} {u' : Fin 2 → ℝ} {x : ℝ}
    (hM : HasDerivAt M M' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun ξ ↦ M ξ *ᵥ u ξ) (M' *ᵥ u x + M x *ᵥ u') x := by
  rw [hasDerivAt_matrix_iff] at hM
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  convert ((hM i 0).mul (hu 0)).add ((hM i 1).mul (hu 1)) using 1
  · ext ξ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma hasDerivAt_matrix_mul {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' N' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hM : HasDerivAt M M' x) (hN : HasDerivAt N N' x) :
    HasDerivAt (fun ξ ↦ M ξ * N ξ) (M' * N x + M x * N') x := by
  rw [hasDerivAt_matrix_iff] at hM hN ⊢
  intro i j
  convert ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j)) using 1
  · ext ξ; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma hasDerivAt_matrix_inv_of_nhds {V Vinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {V' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} (hV : HasDerivAt V V' x)
    (hnhds : ∀ᶠ ξ in 𝓝 x, V ξ * Vinv ξ = 1 ∧ Vinv ξ * V ξ = 1) :
    HasDerivAt Vinv (-(Vinv x * V' * Vinv x)) x := by
  have hV_e := hasDerivAt_matrix_iff.mp hV
  have hdet_deriv : DifferentiableAt ℝ (fun ξ ↦ (V ξ).det) x := by
    simpa [Matrix.det_fin_two] using
      ((hV_e 0 0).differentiableAt.fun_mul (hV_e 1 1).differentiableAt).fun_sub
        ((hV_e 0 1).differentiableAt.fun_mul (hV_e 1 0).differentiableAt)
  have hVinv_x : V x * Vinv x = 1 ∧ Vinv x * V x = 1 := hnhds.self_of_nhds
  have hdet_ne : (V x).det ≠ 0 := by
    intro h0
    have hdet1 : (V x * Vinv x).det = 1 := by rw [hVinv_x.1, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hadj_deriv : ∀ i j, DifferentiableAt ℝ (fun ξ ↦ (V ξ).adjugate i j) x := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact (hV_e 1 1).differentiableAt
    · exact (hV_e 0 1).differentiableAt.neg
    · exact (hV_e 1 0).differentiableAt.neg
    · exact (hV_e 0 0).differentiableAt
  have h_eq : ∀ᶠ ξ in 𝓝 x, Vinv ξ = (V ξ)⁻¹ := by
    filter_upwards [hnhds] with ξ hξ; exact (Matrix.inv_eq_right_inv hξ.1).symm
  have hVinv_diff : ∀ i j, DifferentiableAt ℝ (fun ξ ↦ Vinv ξ i j) x := fun i j ↦ by
    have hinv_diff : DifferentiableAt ℝ (fun ξ ↦ (V ξ)⁻¹ i j) x := by
      have heq : (fun ξ ↦ (V ξ)⁻¹ i j) = fun ξ ↦ ((V ξ).det)⁻¹ * (V ξ).adjugate i j := by
        ext ξ; simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]; exact (hdet_deriv.inv hdet_ne).fun_mul (hadj_deriv i j)
    refine hinv_diff.congr_of_eventuallyEq ?_
    filter_upwards [h_eq] with ξ hξ; rw [hξ]
  let W' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ deriv (fun ξ ↦ Vinv ξ i j) x
  have hVinv_deriv : HasDerivAt Vinv W' x :=
    hasDerivAt_matrix_iff.mpr fun i j ↦ (hVinv_diff i j).hasDerivAt
  have hprod_e : ∀ i j, HasDerivAt (fun ξ ↦ (V ξ * Vinv ξ) i j) 0 x := by
    intro i j
    refine (hasDerivAt_const x ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with ξ hξ
    rw [hξ.1]
  have hprod' := hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hV hVinv_deriv)
  have hzero : V' * Vinv x + V x * W' = 0 := by
    ext i j
    exact (hprod' i j).unique (hprod_e i j)
  have hsolve : W' = -(Vinv x * V' * Vinv x) := by
    calc W' = (Vinv x * V x) * W' := by rw [hVinv_x.2, one_mul]
      _ = Vinv x * (V x * W') := Matrix.mul_assoc _ _ _
      _ = Vinv x * (-(V' * Vinv x)) := by rw [eq_neg_of_add_eq_zero_right hzero]
      _ = -(Vinv x * V' * Vinv x) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
  rwa [hsolve] at hVinv_deriv

/-- Diagonalization of the physical $2 \times 2$ hyperbolic system
$U_t + A(x) U_x = B(x) U + F(x, t)$ into characteristic variables $W(x, t) = V(x)^{-1} U(x, t)$
solving $W_t + \Lambda(x) W_x = \tilde{B}(x) W + \tilde{F}(x, t)$, where
$A(x) = V(x) \Lambda(x) V(x)^{-1}$,
$\tilde{B}(x) = -\Lambda(x) V(x)^{-1} V_x(x) + V(x)^{-1} B(x) V(x)$, and
$\tilde{F}(x, t) = V(x)^{-1} F(x, t)$.
Here `Vinv` is required to invert `V` on a neighborhood of each point of $[0, L]$ so that
$V^{-1}$ is differentiable at the boundary points $0$ and $L$ as well as in the interior. -/
theorem isCharHyperbolicSol_of_physical {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F : ℝ → ℝ → Fin 2 → ℝ} {L : ℝ} {U : ℝ → ℝ → Fin 2 → ℝ} {cBar : ℝ → ℝ}
    (V Vinv V' : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hU : IsPhysicalHyperbolicSol A B F L U)
    (hVinv : ∀ x ∈ Icc 0 L, ∀ᶠ ξ in 𝓝 x, V ξ * Vinv ξ = 1 ∧ Vinv ξ * V ξ = 1)
    (hA : ∀ x ∈ Icc 0 L, A x = V x * diagSpeedMat cBar x * Vinv x)
    (hV' : ∀ x ∈ Icc 0 L, HasDerivAt V (V' x) x) :
    IsCharHyperbolicSol cBar
      (fun x ↦ -(diagSpeedMat cBar x * Vinv x * V' x) + Vinv x * B x * V x)
      (fun x t ↦ Vinv x *ᵥ F x t) L (fun x t ↦ Vinv x *ᵥ U x t) := by
  rw [isCharHyperbolicSol_iff]
  rw [isPhysicalHyperbolicSol_iff] at hU
  intro x hx t ht
  obtain ⟨Ut, Ux, hUt, hUx, hpde⟩ := hU x hx t ht
  have hinv_x : V x * Vinv x = 1 ∧ Vinv x * V x = 1 := (hVinv x hx).self_of_nhds
  have hVinv' : HasDerivAt Vinv (-(Vinv x * V' x * Vinv x)) x :=
    hasDerivAt_matrix_inv_of_nhds (hV' x hx) (hVinv x hx)
  refine ⟨Vinv x *ᵥ Ut, -(Vinv x * V' x * Vinv x) *ᵥ U x t + Vinv x *ᵥ Ux, ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    convert ((hasDerivAt_const t (Vinv x i 0)).mul (hasDerivAt_pi.mp hUt 0)).add
      ((hasDerivAt_const t (Vinv x i 1)).mul (hasDerivAt_pi.mp hUt 1)) using 1
    · ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact hasDerivAt_matrix_mulVec hVinv' hUx
  · have hmul_pde := congrArg (fun v ↦ Vinv x *ᵥ v) hpde
    simp only [Matrix.mulVec_add] at hmul_pde
    have h_ux_term :
        Vinv x *ᵥ (A x *ᵥ Ux) =
          diagSpeedMat cBar x *ᵥ (-(Vinv x * V' x * Vinv x) *ᵥ U x t + Vinv x *ᵥ Ux) +
            (diagSpeedMat cBar x * Vinv x * V' x) *ᵥ (Vinv x *ᵥ U x t) := by
      calc Vinv x *ᵥ (A x *ᵥ Ux)
          = ((Vinv x * V x) * diagSpeedMat cBar x * Vinv x) *ᵥ Ux := by
              rw [hA x hx, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = diagSpeedMat cBar x *ᵥ (Vinv x *ᵥ Ux) := by
              rw [hinv_x.2, one_mul, Matrix.mulVec_mulVec]
        _ = diagSpeedMat cBar x *ᵥ (-(Vinv x * V' x * Vinv x) *ᵥ U x t + Vinv x *ᵥ Ux) +
              (diagSpeedMat cBar x * Vinv x * V' x) *ᵥ (Vinv x *ᵥ U x t) := by
              have h1 : diagSpeedMat cBar x *ᵥ ((Vinv x * V' x * Vinv x) *ᵥ U x t) =
                  (diagSpeedMat cBar x * Vinv x * V' x * Vinv x) *ᵥ U x t := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              have hsub : (diagSpeedMat cBar x * Vinv x * V' x) *ᵥ (Vinv x *ᵥ U x t) =
                  (diagSpeedMat cBar x * Vinv x * V' x * Vinv x) *ᵥ U x t := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              rw [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, h1, hsub, add_assoc,
                add_comm (diagSpeedMat cBar x *ᵥ (Vinv x *ᵥ Ux)), neg_add_cancel_left]
    have h_b_term :
        Vinv x *ᵥ (B x *ᵥ U x t) = (Vinv x * B x * V x) *ᵥ (Vinv x *ᵥ U x t) := by
      calc Vinv x *ᵥ (B x *ᵥ U x t)
          = (Vinv x * B x) *ᵥ ((V x * Vinv x) *ᵥ U x t) := by
              rw [hinv_x.1, Matrix.one_mulVec, Matrix.mulVec_mulVec]
        _ = (Vinv x * B x * V x) *ᵥ (Vinv x *ᵥ U x t) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h_ux_term, h_b_term, ← add_assoc] at hmul_pde
    calc Vinv x *ᵥ Ut +
          diagSpeedMat cBar x *ᵥ (-(Vinv x * V' x * Vinv x) *ᵥ U x t + Vinv x *ᵥ Ux)
        = (Vinv x * B x * V x) *ᵥ (Vinv x *ᵥ U x t) + Vinv x *ᵥ F x t -
            (diagSpeedMat cBar x * Vinv x * V' x) *ᵥ (Vinv x *ᵥ U x t) :=
              eq_sub_of_add_eq hmul_pde
      _ = (-(diagSpeedMat cBar x * Vinv x * V' x) + Vinv x * B x * V x) *ᵥ (Vinv x *ᵥ U x t) +
            Vinv x *ᵥ F x t := by
              simp only [Matrix.add_mulVec, Matrix.neg_mulVec]; abel

/-- Diagonalization theorem specialized to `Vinv x := (V x)⁻¹` using only invertibility
$\det V(x) \neq 0$ on $[0, L]$. -/
theorem isCharHyperbolicSol_of_physical_inv {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F : ℝ → ℝ → Fin 2 → ℝ} {L : ℝ} {U : ℝ → ℝ → Fin 2 → ℝ} {cBar : ℝ → ℝ}
    (V V' : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hU : IsPhysicalHyperbolicSol A B F L U)
    (hdet : ∀ x ∈ Icc 0 L, IsUnit (V x).det)
    (hA : ∀ x ∈ Icc 0 L, A x = V x * diagSpeedMat cBar x * (V x)⁻¹)
    (hV' : ∀ x ∈ Icc 0 L, HasDerivAt V (V' x) x) :
    IsCharHyperbolicSol cBar
      (fun x ↦ -(diagSpeedMat cBar x * (V x)⁻¹ * V' x) + (V x)⁻¹ * B x * V x)
      (fun x t ↦ (V x)⁻¹ *ᵥ F x t) L (fun x t ↦ (V x)⁻¹ *ᵥ U x t) := by
  refine isCharHyperbolicSol_of_physical V (fun x ↦ (V x)⁻¹) V' hU ?_ hA hV'
  intro x hx
  have hV_e := hasDerivAt_matrix_iff.mp (hV' x hx)
  have hdet_cont : ContinuousAt (fun ξ ↦ (V ξ).det) x := by
    simpa [Matrix.det_fin_two] using
      ((hV_e 0 0).continuousAt.fun_mul (hV_e 1 1).continuousAt).fun_sub
        ((hV_e 0 1).continuousAt.fun_mul (hV_e 1 0).continuousAt)
  filter_upwards [hdet_cont.eventually_ne (hdet x hx).ne_zero] with ξ hξ
  have hu : IsUnit (V ξ).det := isUnit_iff_ne_zero.mpr hξ
  exact ⟨Matrix.mul_nonsing_inv (V ξ) hu, Matrix.nonsing_inv_mul (V ξ) hu⟩

end Diagonalization

/-! ### $L^2([0, L]; \mathbb{R}^2)$ Inner Product, Norm, Energy, and Operator Norm -/

section L2Estimates

/-- Spatial $L^2([0, L]; \mathbb{R}^2)$ inner product $(U, W) = \int_0^L U(x)^T W(x)\,dx$. -/
noncomputable def l2Inner (L : ℝ) (U W : ℝ → Fin 2 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, U x ⬝ᵥ W x

theorem l2Inner_def (L : ℝ) (U W : ℝ → Fin 2 → ℝ) :
    l2Inner L U W = ∫ x in (0 : ℝ)..L, U x ⬝ᵥ W x := by rfl

/-- Spatial $L^2([0, L]; \mathbb{R}^2)$ norm $\|U\| = \sqrt{(U, U)}$. -/
noncomputable def l2Norm (L : ℝ) (U : ℝ → Fin 2 → ℝ) : ℝ :=
  Real.sqrt (l2Inner L U U)

theorem l2Norm_def (L : ℝ) (U : ℝ → Fin 2 → ℝ) :
    l2Norm L U = Real.sqrt (l2Inner L U U) := by rfl

/-- Characteristic energy $E(t) = \|W(\cdot, t)\|^2 = (W(\cdot, t), W(\cdot, t))$. -/
noncomputable def charEnergy (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  l2Inner L (fun x ↦ W x t) (fun x ↦ W x t)

theorem charEnergy_def (L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) (t : ℝ) :
    charEnergy L W t = l2Inner L (fun x ↦ W x t) (fun x ↦ W x t) := by rfl

/-- $L^2([0, L]; \mathbb{R}^2)$ operator norm
$\|M\| = \sup \{\|M U\| : U \in C([0, L]; \mathbb{R}^2), \|U\| = 1\}$. -/
noncomputable def l2OpNorm (L : ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ,
    ContinuousOn U (Icc 0 L) ∧ l2Norm L U = 1 ∧ r = l2Norm L (fun x ↦ M x *ᵥ U x)}

theorem l2OpNorm_def (L : ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    l2OpNorm L M = sSup {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ,
      ContinuousOn U (Icc 0 L) ∧ l2Norm L U = 1 ∧ r = l2Norm L (fun x ↦ M x *ᵥ U x)} := by rfl

/-- Continuity of the pointwise dot product of continuous vector functions. -/
theorem continuousOn_dotProduct {α : Type*} [TopologicalSpace α] {s : Set α}
    {U V : α → Fin 2 → ℝ} (hU : ContinuousOn U s) (hV : ContinuousOn V s) :
    ContinuousOn (fun x ↦ U x ⬝ᵥ V x) s := by
  have hsum : ContinuousOn (fun x ↦ U x 0 * V x 0 + U x 1 * V x 1) s :=
    (((continuous_apply (0 : Fin 2)).comp_continuousOn hU).mul
      ((continuous_apply (0 : Fin 2)).comp_continuousOn hV)).add
      (((continuous_apply (1 : Fin 2)).comp_continuousOn hU).mul
      ((continuous_apply (1 : Fin 2)).comp_continuousOn hV))
  exact hsum.congr fun x _ ↦ by simp [dotProduct, Fin.sum_univ_two]

/-- Continuity of the pointwise matrix-vector product of continuous functions. -/
theorem continuousOn_mulVec {α : Type*} [TopologicalSpace α] {s : Set α}
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {U : α → Fin 2 → ℝ}
    (hM : ContinuousOn M s) (hU : ContinuousOn U s) :
    ContinuousOn (fun x ↦ M x *ᵥ U x) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hsum : ContinuousOn (fun x ↦ M x i 0 * U x 0 + M x i 1 * U x 1) s :=
    (((continuous_apply_apply i 0).comp_continuousOn hM).mul
      ((continuous_apply (0 : Fin 2)).comp_continuousOn hU)).add
      (((continuous_apply_apply i 1).comp_continuousOn hM).mul
      ((continuous_apply (1 : Fin 2)).comp_continuousOn hU))
  exact hsum.congr fun x _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Interval integrability of the pointwise dot product of continuous functions on $[0, L]$. -/
theorem intervalIntegrable_dotProduct {L : ℝ} {U V : ℝ → Fin 2 → ℝ}
    (hL : 0 ≤ L) (hU : ContinuousOn U (Icc 0 L)) (hV : ContinuousOn V (Icc 0 L)) :
    IntervalIntegrable (fun x ↦ U x ⬝ᵥ V x) volume 0 L :=
  (continuousOn_dotProduct hU hV).intervalIntegrable_of_Icc hL

/-- Symmetry of the $L^2([0, L]; \mathbb{R}^2)$ inner product. -/
theorem l2Inner_comm (L : ℝ) (U W : ℝ → Fin 2 → ℝ) : l2Inner L U W = l2Inner L W U := by
  simp only [l2Inner_def, dotProduct_comm]

/-- Non-negativity of $(U, U)$ on $[0, L]$ for $L \ge 0$. -/
theorem l2Inner_self_nonneg {L : ℝ} (hL : 0 ≤ L) (U : ℝ → Fin 2 → ℝ) :
    0 ≤ l2Inner L U U := by
  rw [l2Inner_def]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; nlinarith

/-- Non-negativity of the $L^2([0, L]; \mathbb{R}^2)$ norm. -/
theorem l2Norm_nonneg (L : ℝ) (U : ℝ → Fin 2 → ℝ) : 0 ≤ l2Norm L U :=
  Real.sqrt_nonneg _

/-- Squared $L^2([0, L]; \mathbb{R}^2)$ norm equals $(U, U)$ for $L \ge 0$. -/
theorem l2Norm_sq {L : ℝ} (hL : 0 ≤ L) (U : ℝ → Fin 2 → ℝ) :
    l2Norm L U ^ 2 = l2Inner L U U :=
  Real.sq_sqrt (l2Inner_self_nonneg hL U)

/-- Non-negativity of the characteristic energy $E(t)$ for $L \ge 0$. -/
theorem charEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (W : ℝ → ℝ → Fin 2 → ℝ) (t : ℝ) :
    0 ≤ charEnergy L W t :=
  l2Inner_self_nonneg hL _

/-- Left scalar linearity of `l2Inner`. -/
theorem l2Inner_smul_left (L c : ℝ) (U W : ℝ → Fin 2 → ℝ) :
    l2Inner L (fun x ↦ c • U x) W = c * l2Inner L U W := by
  simp only [l2Inner_def, smul_dotProduct, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Right scalar linearity of `l2Inner`. -/
theorem l2Inner_smul_right (L c : ℝ) (U W : ℝ → Fin 2 → ℝ) :
    l2Inner L U (fun x ↦ c • W x) = c * l2Inner L U W := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

/-- Positive homogeneity of the $L^2([0, L]; \mathbb{R}^2)$ norm. -/
theorem l2Norm_smul (L c : ℝ) (U : ℝ → Fin 2 → ℝ) :
    l2Norm L (fun x ↦ c • U x) = |c| * l2Norm L U := by
  rw [l2Norm_def, l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← l2Norm_def]

/-- Cauchy–Schwarz inequality for `l2Inner`:
$|(U, V)| \le \|U\| \|V\|$ for continuous $U, V$ on $[0, L]$ ($L \ge 0$). -/
theorem abs_l2Inner_le {L : ℝ} (hL : 0 ≤ L) {U V : ℝ → Fin 2 → ℝ}
    (hU : ContinuousOn U (Icc 0 L)) (hV : ContinuousOn V (Icc 0 L)) :
    |l2Inner L U V| ≤ l2Norm L U * l2Norm L V := by
  set a := l2Inner L U U
  set b := l2Inner L U V
  set c := l2Inner L V V
  have ha : 0 ≤ a := l2Inner_self_nonneg hL U
  have hc : 0 ≤ c := l2Inner_self_nonneg hL V
  have hUU := intervalIntegrable_dotProduct hL hU hU
  have hUV := intervalIntegrable_dotProduct hL hU hV
  have hVV := intervalIntegrable_dotProduct hL hV hV
  have hquad : ∀ r : ℝ, 0 ≤ a + 2 * r * b + r ^ 2 * c := by
    intro r
    have hnn := l2Inner_self_nonneg hL (fun x ↦ U x + r • V x)
    have hexp : ∀ x, (U x + r • V x) ⬝ᵥ (U x + r • V x) =
        U x ⬝ᵥ U x + (2 * r) * (U x ⬝ᵥ V x) + r ^ 2 * (V x ⬝ᵥ V x) := by
      intro x
      simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (V x) (U x)]
      ring
    have hexpand : l2Inner L (fun x ↦ U x + r • V x) (fun x ↦ U x + r • V x) =
        a + 2 * r * b + r ^ 2 * c := by
      rw [l2Inner_def]
      simp_rw [hexp]
      rw [intervalIntegral.integral_add (hUU.add (hUV.const_mul (2 * r))) (hVV.const_mul (r ^ 2)),
        intervalIntegral.integral_add hUU (hUV.const_mul (2 * r))]
      simp only [intervalIntegral.integral_const_mul, a, b, c, l2Inner_def]
    rwa [hexpand] at hnn
  have hsq : b ^ 2 ≤ a * c := by
    rcases hc.eq_or_lt with hc0 | hc_pos
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have hbad := hquad (-(a + 1) / (2 * b))
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * c = -1 := by
          rw [← hc0]; field_simp [hb_ne]; ring
        linarith
      rw [hb0, ← hc0]; simp
    · have hmin := hquad (-b / c)
      have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ hc_pos] at hmin
      linarith
  rw [← Real.sqrt_sq_eq_abs, l2Norm_def, l2Norm_def, ← Real.sqrt_mul ha]
  exact Real.sqrt_le_sqrt hsq

private lemma sq_linear_comb_le {a b x y C : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    (a * x + b * y) ^ 2 ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := by
  have h1 : |a * x + b * y| ≤ C * (|x| + |y|) := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ C * |x| + C * |y| := by gcongr
      _ = C * (|x| + |y|) := by ring
  have h2 : (C * (|x| + |y|)) ^ 2 ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := by
    have : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs x, sq_abs y, sq_nonneg C]
  calc (a * x + b * y) ^ 2 = |a * x + b * y| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (|x| + |y|)) ^ 2 := by
          rw [sq_le_sq, abs_abs,
            abs_of_nonneg (mul_nonneg hC (add_nonneg (abs_nonneg x) (abs_nonneg y)))]
          exact h1
    _ ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := h2

private lemma continuousOn_entry_bound {L : ℝ} (hL : 0 ≤ L)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hM : ContinuousOn M (Icc 0 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 L, ∀ i j : Fin 2, |M x i j| ≤ C := by
  have hbound : ∀ i j : Fin 2, ∃ Cij : ℝ, ∀ x ∈ Icc 0 L, |M x i j| ≤ Cij := fun i j ↦ by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hL⟩⟩
      (((continuous_apply_apply i j).comp_continuousOn hM).abs)
    exact ⟨|M x₀ i j|, fun x hx ↦ hx₀ hx⟩
  obtain ⟨C00, h00⟩ := hbound 0 0
  obtain ⟨C01, h01⟩ := hbound 0 1
  obtain ⟨C10, h10⟩ := hbound 1 0
  obtain ⟨C11, h11⟩ := hbound 1 1
  refine ⟨max 0 (max (max C00 C01) (max C10 C11)), le_max_left _ _, fun x hx i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (h00 x hx).trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact (h01 x hx).trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact (h10 x hx).trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact (h11 x hx).trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma l2OpNorm_bddAbove {L : ℝ} (hL : 0 ≤ L) {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContinuousOn M (Icc 0 L)) :
    BddAbove {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ,
      ContinuousOn U (Icc 0 L) ∧ l2Norm L U = 1 ∧ r = l2Norm L (fun x ↦ M x *ᵥ U x)} := by
  obtain ⟨C, hC0, hC⟩ := continuousOn_entry_bound hL hM
  refine ⟨2 * C, ?_⟩
  rintro r ⟨U, hU, hUnorm, rfl⟩
  have hpoint : ∀ x ∈ Icc 0 L, (M x *ᵥ U x) ⬝ᵥ (M x *ᵥ U x) ≤ (2 * C) ^ 2 * (U x ⬝ᵥ U x) := by
    intro x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    have ha0 := sq_linear_comb_le hC0 (hC x hx 0 0) (hC x hx 0 1) (x := U x 0) (y := U x 1)
    have ha1 := sq_linear_comb_le hC0 (hC x hx 1 0) (hC x hx 1 1) (x := U x 0) (y := U x 1)
    simp only [← sq]
    linarith
  have hint1 :=
    intervalIntegrable_dotProduct hL (continuousOn_mulVec hM hU) (continuousOn_mulVec hM hU)
  have hint2 := (intervalIntegrable_dotProduct hL hU hU).const_mul ((2 * C) ^ 2)
  have hmono :
      l2Inner L (fun x ↦ M x *ᵥ U x) (fun x ↦ M x *ᵥ U x) ≤ (2 * C) ^ 2 * l2Inner L U U := by
    rw [l2Inner_def, l2Inner_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hL hint1 hint2 hpoint
  rw [← l2Norm_sq hL U, hUnorm, one_pow, mul_one] at hmono
  rw [l2Norm_def]
  calc Real.sqrt (l2Inner L (fun x ↦ M x *ᵥ U x) (fun x ↦ M x *ᵥ U x))
      ≤ Real.sqrt ((2 * C) ^ 2) := Real.sqrt_le_sqrt hmono
    _ = 2 * C := Real.sqrt_sq (by linarith)

private lemma l2OpNorm_nonempty {L : ℝ} (hL : 0 < L) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ,
      ContinuousOn U (Icc 0 L) ∧ l2Norm L U = 1 ∧
        r = l2Norm L (fun x ↦ M x *ᵥ U x)}.Nonempty := by
  let U : ℝ → Fin 2 → ℝ := fun _ ↦ ![1 / Real.sqrt L, 0]
  refine ⟨l2Norm L (fun x ↦ M x *ᵥ U x), U, continuousOn_const, ?_, rfl⟩
  have hsq : l2Inner L U U = 1 := by
    rw [l2Inner_def]
    have hconst : ∀ x, U x ⬝ᵥ U x = 1 / L := fun x ↦ by
      simp only [U, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, one_div]
      field_simp [Real.sqrt_ne_zero'.mpr hL]
      exact (Real.sq_sqrt hL.le).symm
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_one_div_cancel hL.ne'
  rw [l2Norm_def, hsq, Real.sqrt_one]

/-- Non-negativity of the $L^2([0, L]; \mathbb{R}^2)$ operator norm for continuous $M$ on $[0, L]$
when $L > 0$. -/
theorem l2OpNorm_nonneg {L : ℝ} (hL : 0 < L) {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContinuousOn M (Icc 0 L)) : 0 ≤ l2OpNorm L M := by
  obtain ⟨r, U, hU1, hU2, rfl⟩ := l2OpNorm_nonempty hL M
  exact le_trans (l2Norm_nonneg L _) (le_csSup (l2OpNorm_bddAbove hL.le hM) ⟨U, hU1, hU2, rfl⟩)

private lemma eq_zero_on_Icc_of_l2Norm_eq_zero {L : ℝ} (hL : 0 < L) {W : ℝ → Fin 2 → ℝ}
    (hW : ContinuousOn W (Icc 0 L)) (hW0 : l2Norm L W = 0) :
    ∀ x ∈ Icc 0 L, W x = 0 := by
  have hint_zero : ∫ x in (0 : ℝ)..L, W x ⬝ᵥ W x = 0 := by
    rw [← l2Inner_def, ← l2Norm_sq hL.le W, hW0, sq, zero_mul]
  have hf_cont : ContinuousOn (fun x ↦ W x ⬝ᵥ W x) (Icc 0 L) := continuousOn_dotProduct hW hW
  have hf_nn : ∀ x ∈ Icc 0 L, 0 ≤ W x ⬝ᵥ W x := fun x _ ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; nlinarith
  have hf_int : IntervalIntegrable (fun x ↦ W x ⬝ᵥ W x) volume 0 L :=
    intervalIntegrable_dotProduct hL.le hW hW
  have hzero_Icc : ∀ x ∈ Icc 0 L, W x ⬝ᵥ W x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < W x ⬝ᵥ W x := lt_of_le_of_ne (hf_nn x hx) (Ne.symm hne)
    have hev : ∀ᶠ y in 𝓝[Icc 0 L] x, (W x ⬝ᵥ W x) / 2 < W y ⬝ᵥ W y :=
      (hf_cont x hx).eventually (Ioi_mem_nhds (half_lt_self hpos))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let a' : ℝ := if x = 0 then 0 else max 0 (x - δ / 2)
    let b' : ℝ := if x = 0 then min L (δ / 2) else x
    have hab' : a' < b' := by
      by_cases hx0 : x = 0
      · simp [a', b', hx0, hL, half_pos hδ]
      · simp only [a', b', hx0, ↓reduceIte, max_lt_iff]
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), by linarith⟩
    have ha'_ge : 0 ≤ a' := by by_cases hx0 : x = 0 <;> simp [a', hx0]
    have hb'_le : b' ≤ L := by by_cases hx0 : x = 0 <;> simp [b', hx0, hx.2]
    have hsub : Icc a' b' ⊆ Icc 0 L := Icc_subset_Icc ha'_ge hb'_le
    have hlow : ∀ y ∈ Icc a' b', (W x ⬝ᵥ W x) / 2 ≤ W y ⬝ᵥ W y := fun y hy ↦ by
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        by_cases hx0 : x = 0
        · simp only [a', b', hx0, ↓reduceIte] at hy
          have h1 : y ≤ δ / 2 := hy.2.trans (min_le_right _ _)
          constructor <;> linarith [hy.1]
        · simp only [a', b', hx0, ↓reduceIte] at hy
          have h1 : x - δ / 2 ≤ y := le_trans (le_max_right _ _) hy.1
          constructor <;> linarith [hy.2]
      exact (hball hy_dist (hsub hy)).le
    have hlb : (b' - a') * ((W x ⬝ᵥ W x) / 2) ≤ ∫ y in a'..b', W y ⬝ᵥ W y := by
      have hm := intervalIntegral.integral_mono_on hab'.le
        (intervalIntegrable_const (c := (W x ⬝ᵥ W x) / 2) (μ := volume))
        ((hf_cont.mono hsub).intervalIntegrable_of_Icc hab'.le) hlow
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm
    have hsub_le : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ L →
        ∫ y in u..v, W y ⬝ᵥ W y ≤ ∫ y in (0 : ℝ)..L, W y ⬝ᵥ W y := fun {u v} hu huv hvL ↦ by
      have h0u : 0 ≤ ∫ y in (0 : ℝ)..u, W y ⬝ᵥ W y :=
        intervalIntegral.integral_nonneg hu fun y hy ↦ hf_nn y ⟨hy.1, hy.2.trans (huv.trans hvL)⟩
      have hvL' : 0 ≤ ∫ y in v..L, W y ⬝ᵥ W y :=
        intervalIntegral.integral_nonneg hvL fun y hy ↦ hf_nn y ⟨(hu.trans huv).trans hy.1, hy.2⟩
      have hmem : ∀ {z : ℝ}, 0 ≤ z → z ≤ L → z ∈ uIcc 0 L := fun {z} hz0 hzL ↦ by
        rw [uIcc_of_le hL.le]; exact ⟨hz0, hzL⟩
      have hs1 : (∫ y in (0 : ℝ)..u, W y ⬝ᵥ W y) + ∫ y in u..v, W y ⬝ᵥ W y =
          ∫ y in (0 : ℝ)..v, W y ⬝ᵥ W y :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_int.mono_set (uIcc_subset_Icc (hmem le_rfl hL.le) (hmem hu (huv.trans hvL))))
          (hf_int.mono_set (uIcc_subset_Icc (hmem hu (huv.trans hvL)) (hmem (hu.trans huv) hvL)))
      have hs2 : (∫ y in (0 : ℝ)..v, W y ⬝ᵥ W y) + ∫ y in v..L, W y ⬝ᵥ W y =
          ∫ y in (0 : ℝ)..L, W y ⬝ᵥ W y :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_int.mono_set (uIcc_subset_Icc (hmem le_rfl hL.le) (hmem (hu.trans huv) hvL)))
          (hf_int.mono_set (uIcc_subset_Icc (hmem (hu.trans huv) hvL) (hmem hL.le le_rfl)))
      linarith
    have hpos_int : 0 < (b' - a') * ((W x ⬝ᵥ W x) / 2) :=
      mul_pos (sub_pos.mpr hab') (half_pos hpos)
    linarith [hsub_le ha'_ge hab'.le hb'_le]
  intro x hx
  have hd := hzero_Icc x hx
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at hd
  have h0 : W x 0 = 0 := by nlinarith
  have h1 : W x 1 = 0 := by nlinarith
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Operator-norm bound $\|M W\| \le \|M\| \|W\|$ on $L^2([0, L]; \mathbb{R}^2)$ for $L > 0$
and continuous $M, W$ on $[0, L]$. -/
theorem l2Norm_mulVec_le_l2OpNorm {L : ℝ} (hL : 0 < L) {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {W : ℝ → Fin 2 → ℝ} (hM : ContinuousOn M (Icc 0 L)) (hW : ContinuousOn W (Icc 0 L)) :
    l2Norm L (fun x ↦ M x *ᵥ W x) ≤ l2OpNorm L M * l2Norm L W := by
  rcases (l2Norm_nonneg L W).eq_or_lt with hW0 | hWpos
  · have hW0' : l2Norm L W = 0 := hW0.symm
    have hzero := eq_zero_on_Icc_of_l2Norm_eq_zero hL hW hW0'
    have hMW0 : l2Inner L (fun x ↦ M x *ᵥ W x) (fun x ↦ M x *ᵥ W x) = 0 := by
      rw [l2Inner_def]
      have hcongr :
          ∫ x in (0 : ℝ)..L, (M x *ᵥ W x) ⬝ᵥ (M x *ᵥ W x) = ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hL.le] at hx
        simp [hzero x hx]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [l2Norm_def, hMW0, Real.sqrt_zero, hW0', mul_zero]
  · set c := l2Norm L W
    let U : ℝ → Fin 2 → ℝ := fun x ↦ c⁻¹ • W x
    have hUcont : ContinuousOn U (Icc 0 L) := hW.const_smul c⁻¹
    have hUnorm : l2Norm L U = 1 := by
      rw [l2Norm_smul L c⁻¹ W, abs_of_pos (inv_pos.mpr hWpos), inv_mul_cancel₀ hWpos.ne']
    have hmem : l2Norm L (fun x ↦ M x *ᵥ U x) ∈
        {r : ℝ | ∃ U' : ℝ → Fin 2 → ℝ,
          ContinuousOn U' (Icc 0 L) ∧ l2Norm L U' = 1 ∧
          r = l2Norm L (fun x ↦ M x *ᵥ U' x)} :=
      ⟨U, hUcont, hUnorm, rfl⟩
    have hsup : l2Norm L (fun x ↦ M x *ᵥ U x) ≤ l2OpNorm L M :=
      le_csSup (l2OpNorm_bddAbove hL.le hM) hmem
    have hscale : l2Norm L (fun x ↦ M x *ᵥ U x) = c⁻¹ * l2Norm L (fun x ↦ M x *ᵥ W x) := by
      have h_eq : (fun x ↦ M x *ᵥ U x) = fun x ↦ c⁻¹ • (M x *ᵥ W x) := by
        ext x i; simp [U, Matrix.mulVec_smul]
      rw [h_eq, l2Norm_smul L c⁻¹ _, abs_of_pos (inv_pos.mpr hWpos)]
    rw [hscale, inv_mul_le_iff₀ hWpos, mul_comm] at hsup
    exact hsup

/-- Combined Cauchy–Schwarz and operator-norm estimate
$|(U, M W)| \le \|M\| \|U\| \|W\|$. -/
theorem abs_l2Inner_mulVec_le {L : ℝ} (hL : 0 < L) {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U W : ℝ → Fin 2 → ℝ} (hM : ContinuousOn M (Icc 0 L))
    (hU : ContinuousOn U (Icc 0 L)) (hW : ContinuousOn W (Icc 0 L)) :
    |l2Inner L U (fun x ↦ M x *ᵥ W x)| ≤ l2OpNorm L M * l2Norm L U * l2Norm L W := by
  have hcs := abs_l2Inner_le hL.le hU (continuousOn_mulVec hM hW)
  have hop := l2Norm_mulVec_le_l2OpNorm hL hM hW
  calc |l2Inner L U (fun x ↦ M x *ᵥ W x)|
      ≤ l2Norm L U * l2Norm L (fun x ↦ M x *ᵥ W x) := hcs
    _ ≤ l2Norm L U * (l2OpNorm L M * l2Norm L W) :=
        mul_le_mul_of_nonneg_left hop (l2Norm_nonneg L U)
    _ = l2OpNorm L M * l2Norm L U * l2Norm L W := by ring

end L2Estimates

end Papers.arxiv_2412_05399
