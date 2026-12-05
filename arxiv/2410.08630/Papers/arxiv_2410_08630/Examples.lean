module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis Pedro Lara, "A note on
   linear differential equations with variable coefficients", arXiv:2410.08630,
   https://arxiv.org/abs/2410.08630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08630/README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2410_08630.PlanarSpectral

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Periodic and Variable-Coefficient Planar Systems: Examples and Scalar Reductions

This module formalizes Section 5 ("Some examples", `\label{37}` through `\label{47}`) of
M. Gadella and L. P. Lara, *"A note on linear differential equations with variable coefficients"*,
`arXiv:2410.08630v1` (2024; CC0 1.0 Universal public-domain dedication,
`https://arxiv.org/abs/2410.08630`).

We formalize the Grau–Peralta-Salas system (`grauMatrix`), its `planarCommMatrix` form when
`σ₂ ≠ 0`, its unconditional direction-matrix commutativity (`grauDirMatrix`), the Floquet
generator `grauAverageMatrix` and its eigenvalues over `ℂ` and `ℝ`, uniform Lyapunov asymptotic
stability for `σ₀ < 0` and `1 < σ₁ * σ₂`, and the trajectory `grauParticularSol` (bridging it to
`matrixPrimitive` and `TauCeti.dysonSeriesLeft`). We then prove the scalar second-order ODE
equivalence (`planarLogShift`), define `gaussianErfi` via upstream `Complex.erf` (proving both
`(-Complex.I * Complex.erf (Complex.I * t))` and its integral formula), verify the closed-form
solution `gaussianSecondOrderSol`, and prove the parametric and damped harmonic oscillator
specializations.

## Main declarations

* `Papers.arxiv_2410_08630.grauMatrix`, `Papers.arxiv_2410_08630.grauDirMatrix`,
  `Papers.arxiv_2410_08630.grauMatrix_eq_planarCommMatrix`,
  `Papers.arxiv_2410_08630.grauDirMatrix_sq`,
  `Papers.arxiv_2410_08630.commute_grauMatrix_matrixPrimitive`,
  `Papers.arxiv_2410_08630.grauAverageMatrix`,
  `Papers.arxiv_2410_08630.exp_smul_grauAverageMatrix_eq_dysonSeriesLeft`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_grauMatrix`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_complex_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_real_iff`: Grau–Peralta-Salas system
  and Floquet theory.
* `Papers.arxiv_2410_08630.exp_matrixPrimitive_grauMatrix_of_one_lt`,
  `Papers.arxiv_2410_08630.exists_pos_forall_norm_grau_le`,
  `Papers.arxiv_2410_08630.grau_asymptotically_stable_of_neg_of_one_lt`,
  `Papers.arxiv_2410_08630.grau_stability_strictly_weakens`,
  `Papers.arxiv_2410_08630.grauParticularPhase`, `Papers.arxiv_2410_08630.grauParticularSol`,
  `Papers.arxiv_2410_08630.periodic_neg_cos_sq`,
  `Papers.arxiv_2410_08630.grauParticularSol_zero`,
  `Papers.arxiv_2410_08630.hasDerivAt_grauParticularSol`,
  `Papers.arxiv_2410_08630.grauParticularSol_eq_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_particular_iff`: stability and
  trajectory `(40)`.
* `Papers.arxiv_2410_08630.planarLogShift`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_mulVec_iff_secondOrder`,
  `Papers.arxiv_2410_08630.exists_hasDerivAt_planarCommMatrix_of_secondOrder`,
  `Papers.arxiv_2410_08630.gaussianErfi`,
  `Papers.arxiv_2410_08630.gaussianErfi_eq_neg_I_mul_erf`,
  `Papers.arxiv_2410_08630.gaussianErfi_eq_integral`,
  `Papers.arxiv_2410_08630.gaussianCoeff11`,
  `Papers.arxiv_2410_08630.gaussianSecondOrderSol`,
  `Papers.arxiv_2410_08630.gaussianSecondOrderSol_eq_planarFundMatrix_mulVec`,
  `Papers.arxiv_2410_08630.exists_hasDerivAt_gaussianSecondOrderSol`: scalar second-order
  reduction and `erfi` solution.
* `Papers.arxiv_2410_08630.parametricOscillator_lhs_eq`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_parametricOscillator_iff`,
  `Papers.arxiv_2410_08630.dampedOscillator_lhs_eq`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_dampedOscillator_iff`,
  `Papers.arxiv_2410_08630.tendsto_zero_of_dampedOscillator`: parametric and damped harmonic
  oscillator specializations.
* `Papers.arxiv_2410_08630.erratum4_eq39_counterexample`,
  `Papers.arxiv_2410_08630.erratum4_eq41_counterexample`,
  `Papers.arxiv_2410_08630.erratum4_eq44_counterexample`: real-analytic counterexample witnesses
  for Section 5.

## Source correspondence

* `\label{37}`, `\label{38}`: `Papers.arxiv_2410_08630.grauMatrix`,
  `Papers.arxiv_2410_08630.grauDirMatrix`,
  `Papers.arxiv_2410_08630.grauMatrix_eq_planarCommMatrix`,
  `Papers.arxiv_2410_08630.grauDirMatrix_sq`,
  `Papers.arxiv_2410_08630.grauMatrix_eq_smul_one_add`,
  `Papers.arxiv_2410_08630.commute_grauMatrix_matrixPrimitive` (generalizing `(38)` to include
  `σ₂ = 0` via `grauDirMatrix`).
* `\label{39}` and lines 381–388: `Papers.arxiv_2410_08630.grauAverageMatrix`,
  `Papers.arxiv_2410_08630.exp_smul_grauAverageMatrix_eq_dysonSeriesLeft`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_grauMatrix`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_complex_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_real_iff`,
  `Papers.arxiv_2410_08630.exp_matrixPrimitive_grauMatrix_of_one_lt`,
  `Papers.arxiv_2410_08630.grau_asymptotically_stable_of_neg_of_one_lt`,
  `Papers.arxiv_2410_08630.grau_stability_strictly_weakens`.
* `\label{40}`: `Papers.arxiv_2410_08630.grauParticularPhase`,
  `Papers.arxiv_2410_08630.grauParticularSol`, `Papers.arxiv_2410_08630.periodic_neg_cos_sq`,
  `Papers.arxiv_2410_08630.grauParticularSol_zero`,
  `Papers.arxiv_2410_08630.hasDerivAt_grauParticularSol`,
  `Papers.arxiv_2410_08630.grauParticularSol_eq_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_particular_iff` (making explicit
  the parameters `(σ₀, σ₁, σ₂) = (-1, -2, -1)` and `a(t) = -cos² t` with period `T = π`).
* `\label{41}`–`\label{44}`: `Papers.arxiv_2410_08630.planarLogShift`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_mulVec_iff_secondOrder`,
  `Papers.arxiv_2410_08630.exists_hasDerivAt_planarCommMatrix_of_secondOrder`,
  `Papers.arxiv_2410_08630.gaussianErfi`,
  `Papers.arxiv_2410_08630.gaussianErfi_eq_neg_I_mul_erf`,
  `Papers.arxiv_2410_08630.gaussianErfi_eq_integral`,
  `Papers.arxiv_2410_08630.gaussianCoeff11`, `Papers.arxiv_2410_08630.gaussianSecondOrderSol`,
  `Papers.arxiv_2410_08630.gaussianSecondOrderSol_eq_planarFundMatrix_mulVec`,
  `Papers.arxiv_2410_08630.exists_hasDerivAt_gaussianSecondOrderSol`.
* `\label{45}`–`\label{47}`: `Papers.arxiv_2410_08630.parametricOscillator_lhs_eq`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_parametricOscillator_iff`,
  `Papers.arxiv_2410_08630.dampedOscillator_lhs_eq`,
  `Papers.arxiv_2410_08630.forall_planarCommMatrix_dampedOscillator_iff`,
  `Papers.arxiv_2410_08630.tendsto_zero_of_dampedOscillator`.

## Formalization Notes

In `arXiv:2410.08630v1`, Section 5 contains three formula discrepancies (alongside minor
cross-reference typos on lines 371, 381, and 400 and a printed `=` for `+` in display `(45)`):
1. Equation `(39)` prints `∫_0^t a(s) ds` instead of the full-period integral `∫_0^T a(s) ds`
   (`Papers.arxiv_2410_08630.erratum4_eq39_counterexample`).
2. Equation `(41)` writes `-α a₁₂` instead of `-α a₁₂²`
   (`Papers.arxiv_2410_08630.erratum4_eq41_counterexample`).
3. Equation `(44)` places `2 γ cosh(...) - β sinh(...)` inside `exp{...}` and omits the Gaussian
   prefactor `exp(-t² / 2)` (`Papers.arxiv_2410_08630.erratum4_eq44_counterexample`); the
   repaired formula is `Papers.arxiv_2410_08630.gaussianSecondOrderSol`.
-/

public section

namespace Papers.arxiv_2410_08630

open Set intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

section PrivateHelpers

private lemma hasDerivAt_matrix_iff {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {f : ℝ → Matrix m n α} {f' : Matrix m n α} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i ↦ f s i) (φ' := fun i ↦ f' i)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

private lemma exp_smul_eq_of_hasDerivAt {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M : B} {F : ℝ → B} (hF0 : F 0 = 1)
    (hF : ∀ g : ℝ, HasDerivAt F (M * F g) g) (g : ℝ) : NormedSpace.exp (g • M) = F g := by
  let G : ℝ → B := fun s ↦ NormedSpace.exp ((-s) • M) * F s
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hleft : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M))
        (-(NormedSpace.exp ((-s) • M) * M)) s := by
      simpa only [smul_neg, neg_smul, mul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) s
    exact (hleft.mul (hF s)).congr_deriv (by rw [neg_mul, mul_assoc, neg_add_cancel])
  have hconst : G g = 1 := by
    rw [is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt) (fun s ↦ (hG s).deriv) g 0]
    simp [G, hF0]
  calc NormedSpace.exp (g • M)
      = NormedSpace.exp (g • M) * G g := by rw [hconst, mul_one]
    _ = (NormedSpace.exp (g • M) * NormedSpace.exp ((-g) • M)) * F g := by simp only [G, mul_assoc]
    _ = NormedSpace.exp ((g + -g) • M) * F g := by rw [← NormedSpace.exp_add_smul]
    _ = F g := by simp
end PrivateHelpers

/-! ### Grau–Peralta-Salas Periodic System -/

section GrauSystem

/-- The `2 × 2` matrix `[[σ₀ - a(t), -σ₂ a(t)], [σ₁ a(t), σ₀ + a(t)]]`. -/
def grauMatrix (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₀ - a t else -σ₂ * a t)
    else (if j = 0 then σ₁ * a t else σ₀ + a t)
/-- Unfolded `Matrix.of` formula for `grauMatrix`. -/
theorem grauMatrix_def (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    grauMatrix σ₀ σ₁ σ₂ a t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then σ₀ - a t else -σ₂ * a t)
      else (if j = 0 then σ₁ * a t else σ₀ + a t) := by rfl
@[simp, grind =] theorem grauMatrix_apply (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    grauMatrix σ₀ σ₁ σ₂ a t i j =
      if i = 0 then (if j = 0 then σ₀ - a t else -σ₂ * a t)
      else (if j = 0 then σ₁ * a t else σ₀ + a t) := by rfl

/-- Continuity of `grauMatrix` for continuous `a : ℝ → ℝ`. -/
theorem continuous_grauMatrix (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (grauMatrix σ₀ σ₁ σ₂ a) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, grauMatrix_apply, ↓reduceIte, one_ne_zero]
  · exact continuous_const.sub ha
  · exact continuous_const.mul ha
  · exact continuous_const.mul ha
  · exact continuous_const.add ha

/-- Periodicity of `grauMatrix` inherited from `Function.Periodic a T`. -/
theorem periodic_grauMatrix (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} {T : ℝ} (ha : Function.Periodic a T) :
    Function.Periodic (grauMatrix σ₀ σ₁ σ₂ a) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha t]

/-- Representation of `grauMatrix` as `planarCommMatrix` when `σ₂ ≠ 0`. -/
theorem grauMatrix_eq_planarCommMatrix (σ₀ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (a : ℝ → ℝ) (t : ℝ) :
    grauMatrix σ₀ σ₁ σ₂ a t =
      planarCommMatrix (-σ₁ / σ₂) (-2 / σ₂) (σ₀ - a t) (-σ₂ * a t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, grauMatrix_apply, planarCommMatrix_apply,
      ↓reduceIte, one_ne_zero]
  · field_simp [hσ₂]
  · field_simp [hσ₂]; ring

/-- The constant traceless direction matrix `[[-1, -σ₂], [σ₁, 1]]` underlying `grauMatrix`. -/
def grauDirMatrix (σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else -σ₂) else (if j = 0 then σ₁ else 1)
/-- Unfolded `Matrix.of` formula for `grauDirMatrix`. -/
theorem grauDirMatrix_def (σ₁ σ₂ : ℝ) :
    grauDirMatrix σ₁ σ₂ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else -σ₂) else (if j = 0 then σ₁ else 1) := by rfl
@[simp, grind =] theorem grauDirMatrix_apply (σ₁ σ₂ : ℝ) (i j : Fin 2) :
    grauDirMatrix σ₁ σ₂ i j =
      if i = 0 then (if j = 0 then -1 else -σ₂) else (if j = 0 then σ₁ else 1) := by rfl

/-- Square identity `grauDirMatrix σ₁ σ₂ ^ 2 = (1 - σ₁ * σ₂) • 1`. -/
theorem grauDirMatrix_sq (σ₁ σ₂ : ℝ) : grauDirMatrix σ₁ σ₂ ^ 2 = (1 - σ₁ * σ₂) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      grauDirMatrix_apply, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] <;> ring

/-- Unconditional decomposition `grauMatrix σ₀ σ₁ σ₂ a t = σ₀ • 1 + a t • grauDirMatrix σ₁ σ₂`. -/
theorem grauMatrix_eq_smul_one_add (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    grauMatrix σ₀ σ₁ σ₂ a t = σ₀ • 1 + a t • grauDirMatrix σ₁ σ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, mul_comm]

/-- Decomposition of `matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 t` for continuous `a`. -/
theorem matrixPrimitive_grauMatrix (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 t =
      (σ₀ * t) • 1 + (∫ s in 0..t, a s) • grauDirMatrix σ₁ σ₂ := by
  have hint : IntervalIntegrable a MeasureTheory.volume 0 t := ha.intervalIntegrable 0 t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, matrixPrimitive_apply, grauMatrix_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      grauDirMatrix_apply, smul_eq_mul]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const hint, integral_const]; simp; ring
  · rw [intervalIntegral.integral_const_mul]; ring
  · rw [intervalIntegral.integral_const_mul]; ring
  · rw [intervalIntegral.integral_add intervalIntegrable_const hint, integral_const]; simp; ring

/-- Unconditional primitive commutativity `Commute (A t) (∫_0^t A(s) ds)` for `grauMatrix`
at arbitrary real parameters `σ₀, σ₁, σ₂` (including `σ₂ = 0`). -/
theorem commute_grauMatrix_matrixPrimitive (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    Commute (grauMatrix σ₀ σ₁ σ₂ a t) (matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 t) := by
  rw [grauMatrix_eq_smul_one_add, matrixPrimitive_grauMatrix σ₀ σ₁ σ₂ ha]
  have h1 : Commute (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((σ₀ * t) • 1 + (∫ s in 0..t, a s) • grauDirMatrix σ₁ σ₂) := (Commute.one_left _).smul_left σ₀
  have h2 : Commute (a t • grauDirMatrix σ₁ σ₂) ((σ₀ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ((Commute.one_right _).smul_right (σ₀ * t)).smul_left (a t)
  have h3 : Commute (a t • grauDirMatrix σ₁ σ₂) ((∫ s in 0..t, a s) • grauDirMatrix σ₁ σ₂) :=
    ((Commute.refl (grauDirMatrix σ₁ σ₂)).smul_left (a t)).smul_right _
  exact h1.add_left (h2.add_right h3)

/-- The entrywise time-average matrix `(1 / T) ∫_0^T grauMatrix σ₀ σ₁ σ₂ a s ds` over `[0, T]`. -/
noncomputable def grauAverageMatrix (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (1 / T) * ∫ s in 0..T, grauMatrix σ₀ σ₁ σ₂ a s i j
/-- Unfolded `Matrix.of` formula for `grauAverageMatrix`. -/
theorem grauAverageMatrix_def (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (T : ℝ) :
    grauAverageMatrix σ₀ σ₁ σ₂ a T =
      Matrix.of fun i j ↦ (1 / T) * ∫ s in 0..T, grauMatrix σ₀ σ₁ σ₂ a s i j := by rfl
@[simp, grind =]
theorem grauAverageMatrix_apply (σ₀ σ₁ σ₂ : ℝ) (a : ℝ → ℝ) (T : ℝ) (i j : Fin 2) :
    grauAverageMatrix σ₀ σ₁ σ₂ a T i j =
      (1 / T) * ∫ s in 0..T, grauMatrix σ₀ σ₁ σ₂ a s i j := by rfl

/-- Decomposition of `grauAverageMatrix` when `T ≠ 0` and `a` is continuous. -/
theorem grauAverageMatrix_eq_smul_one_add (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    {T : ℝ} (hT : T ≠ 0) :
    grauAverageMatrix σ₀ σ₁ σ₂ a T =
      σ₀ • 1 + ((1 / T) * ∫ s in 0..T, a s) • grauDirMatrix σ₁ σ₂ := by
  have hprim := matrixPrimitive_grauMatrix σ₀ σ₁ σ₂ ha T
  ext i j
  have hij := congrFun (congrFun hprim i) j
  rw [matrixPrimitive_apply] at hij; rw [grauAverageMatrix_apply, hij]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, grauDirMatrix_apply, smul_eq_mul] <;>
    field_simp [hT]

/-- Monodromy identity `exp (T • grauAverageMatrix σ₀ σ₁ σ₂ a T) = dysonSeriesLeft A T` for
continuous `a` and `T ≠ 0`. -/
theorem exp_smul_grauAverageMatrix_eq_dysonSeriesLeft (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ}
    (ha : Continuous a) {T : ℝ} (hT : T ≠ 0) :
    NormedSpace.exp (T • grauAverageMatrix σ₀ σ₁ σ₂ a T) =
      TauCeti.dysonSeriesLeft (grauMatrix σ₀ σ₁ σ₂ a) T := by
  have hsmul : T • grauAverageMatrix σ₀ σ₁ σ₂ a T =
      matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 T := by
    ext i j; rw [Matrix.smul_apply, grauAverageMatrix_apply, matrixPrimitive_apply, smul_eq_mul]
    field_simp [hT]
  rw [hsmul]
  exact exp_matrixPrimitive_zero_eq_dysonSeriesLeft (continuous_grauMatrix σ₀ σ₁ σ₂ ha)
    (commute_grauMatrix_matrixPrimitive σ₀ σ₁ σ₂ ha) T

/-- Floquet representation of `grauMatrix` with generator `grauAverageMatrix` when `a` is
continuous and `T`-periodic with `T ≠ 0`. -/
theorem isFloquetRepresentation_grauMatrix (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic a T) :
    TauCeti.IsFloquetRepresentation (grauMatrix σ₀ σ₁ σ₂ a) T
      (TauCeti.floquetPeriodicFactor (grauMatrix σ₀ σ₁ σ₂ a) (grauAverageMatrix σ₀ σ₁ σ₂ a T))
      (grauAverageMatrix σ₀ σ₁ σ₂ a T) :=
  TauCeti.isFloquetRepresentation_floquetPeriodicFactor (continuous_grauMatrix σ₀ σ₁ σ₂ ha)
    (periodic_grauMatrix σ₀ σ₁ σ₂ hper)
    (exp_smul_grauAverageMatrix_eq_dysonSeriesLeft σ₀ σ₁ σ₂ ha hT)

private lemma grauAverageMatrix_eq_grauMatrix_const (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    {T : ℝ} (hT : T ≠ 0) :
    grauAverageMatrix σ₀ σ₁ σ₂ a T =
      grauMatrix σ₀ σ₁ σ₂ (fun _ ↦ (1 / T) * ∫ s in 0..T, a s) 0 := by
  rw [grauAverageMatrix_eq_smul_one_add σ₀ σ₁ σ₂ ha hT, grauMatrix_eq_smul_one_add]

/-- Complex Floquet-exponent characterization for `grauAverageMatrix`: for continuous `a`,
`T ≠ 0`, and `δ ^ 2 = 1 - σ₁ * σ₂`, the characteristic roots over `ℂ` are
`σ₀ ± (1 / T) * δ * ∫_0^T a(s) ds`. -/
theorem isRoot_charpoly_grauAverageMatrix_complex_iff (σ₀ σ₁ σ₂ : ℝ) {a : ℝ → ℝ}
    (ha : Continuous a) {T : ℝ} (hT : T ≠ 0) {δ : ℂ}
    (hδ : δ ^ 2 = ((1 - σ₁ * σ₂ : ℝ) : ℂ)) (lam : ℂ) :
    ((grauAverageMatrix σ₀ σ₁ σ₂ a T).map Complex.ofReal).charpoly.IsRoot lam ↔
      lam = (σ₀ : ℂ) + (1 / (T : ℂ)) * δ * ((∫ s in 0..T, a s : ℝ) : ℂ) ∨
        lam = (σ₀ : ℂ) - (1 / (T : ℂ)) * δ * ((∫ s in 0..T, a s : ℝ) : ℂ) := by
  set m : ℝ := (1 / T) * ∫ s in 0..T, a s
  let M : Matrix (Fin 2) (Fin 2) ℂ := (grauAverageMatrix σ₀ σ₁ σ₂ a T).map Complex.ofReal
  have hM : M = (grauMatrix σ₀ σ₁ σ₂ (fun _ ↦ m) 0).map Complex.ofReal := by
    simp only [M, m, grauAverageMatrix_eq_grauMatrix_const σ₀ σ₁ σ₂ ha hT]
  have htr : M.trace = 2 * (σ₀ : ℂ) := by
    rw [hM, Matrix.trace_fin_two]
    simp only [Fin.isValue, Matrix.map_apply, grauMatrix_apply, ↓reduceIte, one_ne_zero,
      Complex.ofReal_sub, Complex.ofReal_add]; ring
  have hdet : M.det = (σ₀ : ℂ) ^ 2 - δ ^ 2 * (m : ℂ) ^ 2 := by
    rw [hM, Matrix.det_fin_two, hδ]
    simp only [Fin.isValue, Matrix.map_apply, grauMatrix_apply, ↓reduceIte, one_ne_zero,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_one]; ring
  change M.charpoly.IsRoot lam ↔ _
  simp only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr, hdet, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hsq : lam ^ 2 - 2 * (σ₀ : ℂ) * lam + ((σ₀ : ℂ) ^ 2 - δ ^ 2 * (m : ℂ) ^ 2) =
      (lam - (σ₀ : ℂ)) ^ 2 - ((1 / (T : ℂ)) * δ * ((∫ s in 0..T, a s : ℝ) : ℂ)) ^ 2 := by
    simp only [m, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]; ring
  rw [hsq, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linear_combination h

/-- Real Floquet-exponent characterization for `grauAverageMatrix` when `σ₁ * σ₂ ≤ 1`,
`a` is continuous, and `T ≠ 0`. -/
theorem isRoot_charpoly_grauAverageMatrix_real_iff (σ₀ : ℝ) {σ₁ σ₂ : ℝ} (hσ : σ₁ * σ₂ ≤ 1)
    {a : ℝ → ℝ} (ha : Continuous a) {T : ℝ} (hT : T ≠ 0) (μ : ℝ) :
    (grauAverageMatrix σ₀ σ₁ σ₂ a T).charpoly.IsRoot μ ↔
      μ = σ₀ + (1 / T) * Real.sqrt (1 - σ₁ * σ₂) * (∫ s in 0..T, a s) ∨
        μ = σ₀ - (1 / T) * Real.sqrt (1 - σ₁ * σ₂) * (∫ s in 0..T, a s) := by
  set m : ℝ := (1 / T) * ∫ s in 0..T, a s
  have hM := grauAverageMatrix_eq_grauMatrix_const σ₀ σ₁ σ₂ ha hT
  have htr : (grauAverageMatrix σ₀ σ₁ σ₂ a T).trace = 2 * σ₀ := by
    rw [hM, Matrix.trace_fin_two]; simp; ring
  have hdet : (grauAverageMatrix σ₀ σ₁ σ₂ a T).det = σ₀ ^ 2 - (1 - σ₁ * σ₂) * m ^ 2 := by
    rw [hM, Matrix.det_fin_two]; simp [m]; ring
  have hsq_sqrt : Real.sqrt (1 - σ₁ * σ₂) ^ 2 = 1 - σ₁ * σ₂ := Real.sq_sqrt (sub_nonneg.2 hσ)
  simp only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr, hdet, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hsq : μ ^ 2 - 2 * σ₀ * μ + (σ₀ ^ 2 - (1 - σ₁ * σ₂) * m ^ 2) =
      (μ - σ₀) ^ 2 - ((1 / T) * Real.sqrt (1 - σ₁ * σ₂) * (∫ s in 0..T, a s)) ^ 2 := by
    dsimp only [m]
    linear_combination (((1 / T) * ∫ s in 0..T, a s) ^ 2) * hsq_sqrt
  rw [hsq, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Closed-form elliptic exponential of `g • grauDirMatrix σ₁ σ₂` when `1 < σ₁ * σ₂`. -/
theorem exp_smul_grauDirMatrix_of_one_lt {σ₁ σ₂ : ℝ} (hσ : 1 < σ₁ * σ₂) (g : ℝ) :
    NormedSpace.exp (g • grauDirMatrix σ₁ σ₂) =
      Real.cos (Real.sqrt (σ₁ * σ₂ - 1) * g) • 1 +
        (Real.sin (Real.sqrt (σ₁ * σ₂ - 1) * g) / Real.sqrt (σ₁ * σ₂ - 1)) •
          grauDirMatrix σ₁ σ₂ := by
  set ω := Real.sqrt (σ₁ * σ₂ - 1)
  have hω : ω ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hσ)).ne'
  have hω_sq : ω ^ 2 = σ₁ * σ₂ - 1 := Real.sq_sqrt (sub_nonneg.2 hσ.le)
  let G := grauDirMatrix σ₁ σ₂
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Real.cos (ω * s) • 1 + (Real.sin (ω * s) / ω) • G
  refine exp_smul_eq_of_hasDerivAt (F := F) (by simp [F]) (fun s ↦ ?_) g
  have hmul : G * F s = (-ω * Real.sin (ω * s)) • 1 + Real.cos (ω * s) • G := by
    dsimp only [F, G]
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, grauDirMatrix_sq, smul_smul]
    rw [show (Real.sin (ω * s) / ω) * (1 - σ₁ * σ₂) = -ω * Real.sin (ω * s) by
      rw [show 1 - σ₁ * σ₂ = -ω ^ 2 by linarith]; field_simp [hω], add_comm]
  rw [hmul]; refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
  have hu : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-ω * Real.sin (ω * s)) s :=
    (((hasDerivAt_id' s).const_mul ω).cos).congr_deriv (by ring)
  have hv : HasDerivAt (fun τ ↦ Real.sin (ω * τ) / ω) (Real.cos (ω * s)) s :=
    ((((hasDerivAt_id' s).const_mul ω).sin).div_const ω).congr_deriv (by field_simp [hω])
  change HasDerivAt (fun τ ↦ Real.cos (ω * τ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
      (Real.sin (ω * τ) / ω) * G i j)
    ((-ω * Real.sin (ω * s)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + Real.cos (ω * s) * G i j) s
  exact (hu.mul_const _).add (hv.mul_const _)

/-- Closed-form fundamental matrix `exp (matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 t)` when
`1 < σ₁ * σ₂` and `a` is continuous. -/
theorem exp_matrixPrimitive_grauMatrix_of_one_lt (σ₀ : ℝ) {σ₁ σ₂ : ℝ} (hσ : 1 < σ₁ * σ₂)
    {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    NormedSpace.exp (matrixPrimitive (grauMatrix σ₀ σ₁ σ₂ a) 0 t) =
      Real.exp (σ₀ * t) •
        (Real.cos (Real.sqrt (σ₁ * σ₂ - 1) * ∫ s in 0..t, a s) • 1 +
          (Real.sin (Real.sqrt (σ₁ * σ₂ - 1) * ∫ s in 0..t, a s) / Real.sqrt (σ₁ * σ₂ - 1)) •
            grauDirMatrix σ₁ σ₂) := by
  have hexp1 : NormedSpace.exp ((σ₀ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (σ₀ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedSpace.exp_real_smul_one (A := Matrix (Fin 2) (Fin 2) ℝ) (σ₀ * t)
  rw [matrixPrimitive_grauMatrix σ₀ σ₁ σ₂ ha t,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), hexp1,
    exp_smul_grauDirMatrix_of_one_lt hσ, smul_mul_assoc, one_mul]

/-- Uniform exponential norm estimate for the Grau–Peralta-Salas system when `1 < σ₁ * σ₂`, with
constant `C > 0` independent of `σ₀`, `a`, `t`, and `x`. -/
theorem exists_pos_forall_norm_grau_le (σ₀ : ℝ) {σ₁ σ₂ : ℝ} (hσ : 1 < σ₁ * σ₂) :
    ∃ C > 0, ∀ a : ℝ → ℝ, Continuous a →
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (grauMatrix σ₀ σ₁ σ₂ a t *ᵥ x t) t) →
      ∀ t : ℝ, ‖x t‖ ≤ C * Real.exp (σ₀ * t) * ‖x 0‖ := by
  set ω := Real.sqrt (σ₁ * σ₂ - 1)
  have hω_pos : 0 < ω := Real.sqrt_pos.2 (sub_pos.2 hσ)
  let C : ℝ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖grauDirMatrix σ₁ σ₂‖ / ω + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun a ha x hx t ↦ ?_⟩
  rw [eq_exp_matrixPrimitive_mulVec (continuous_grauMatrix σ₀ σ₁ σ₂ ha)
    (commute_grauMatrix_matrixPrimitive σ₀ σ₁ σ₂ ha) rfl hx t,
    exp_matrixPrimitive_grauMatrix_of_one_lt σ₀ hσ ha t]
  set θ := ω * ∫ s in 0..t, a s
  let M : Matrix (Fin 2) (Fin 2) ℝ := Real.cos θ • 1 + (Real.sin θ / ω) • grauDirMatrix σ₁ σ₂
  have hM_le : ‖M‖ ≤ C := by
    have htri := norm_add_le (Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((Real.sin θ / ω) • grauDirMatrix σ₁ σ₂)
    simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hω_pos] at htri
    have h1 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ)
      (norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have h2 : |Real.sin θ| / ω * ‖grauDirMatrix σ₁ σ₂‖ ≤ ‖grauDirMatrix σ₁ σ₂‖ / ω :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) hω_pos.le) (norm_nonneg _)).trans_eq
        (one_div_mul_eq_div _ _)
    dsimp only [M, C]; linarith
  calc ‖(Real.exp (σ₀ * t) • M) *ᵥ x 0‖
      ≤ ‖Real.exp (σ₀ * t) • M‖ * ‖x 0‖ := Matrix.linfty_opNorm_mulVec _ _
    _ = Real.exp (σ₀ * t) * ‖M‖ * ‖x 0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (σ₀ * t) * C * ‖x 0‖ := by gcongr
    _ = C * Real.exp (σ₀ * t) * ‖x 0‖ := by ring

/-- Global exponential decay, Lyapunov stability at `0`, and global attractivity to `0` for
`grauMatrix` when `a` is continuous, `σ₀ < 0`, and `1 < σ₁ * σ₂`. -/
theorem grau_asymptotically_stable_of_neg_of_one_lt {σ₀ σ₁ σ₂ : ℝ} {a : ℝ → ℝ}
    (ha : Continuous a) (hσ₀ : σ₀ < 0) (hσ : 1 < σ₁ * σ₂) :
    (∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, HasDerivAt x (grauMatrix σ₀ σ₁ σ₂ a t *ᵥ x t) t) →
      ∀ t ≥ 0, ‖x t‖ ≤ C * Real.exp (σ₀ * t) * ‖x 0‖) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, HasDerivAt x (grauMatrix σ₀ σ₁ σ₂ a t *ᵥ x t) t) →
      ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, HasDerivAt x (grauMatrix σ₀ σ₁ σ₂ a t *ᵥ x t) t) →
      Filter.Tendsto x Filter.atTop (𝓝 0)) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_pos_forall_norm_grau_le σ₀ hσ
  refine ⟨⟨C, hC_pos, fun x hx t _ ↦ hbound a ha x hx t⟩, ?_, ?_⟩
  · intro ε hε
    refine ⟨ε / C, div_pos hε hC_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hexp_le := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ₀.le ht)
    have hxt := hbound a ha x hx t
    have hle1 : C * Real.exp (σ₀ * t) * ‖x 0‖ ≤ C * 1 * ‖x 0‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC_pos.le) (norm_nonneg _)
    have hlt : C * ‖x 0‖ < ε := by
      have hm := mul_lt_mul_of_pos_left hx0 hC_pos; rwa [mul_div_cancel₀ ε hC_pos.ne'] at hm
    linarith
  · intro x hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin := Filter.tendsto_id.const_mul_atTop_of_neg hσ₀
    have hexp_t : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (σ₀ * t) * ‖x 0‖)
        Filter.atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul C).mul_const ‖x 0‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (hbound a ha x hx) hexp_t

/-- The parameter condition `σ₀ < 0 ∧ 1 < σ₁ * σ₂` is strictly weaker than
`σ₀ < 0 ∧ σ₁ < 0 ∧ σ₂ < 0 ∧ 1 < σ₁ * σ₂` (witnessed on the positive branch `σ₁ > 0, σ₂ > 0`). -/
theorem grau_stability_strictly_weakens :
    (∀ σ₀ σ₁ σ₂ : ℝ, σ₀ < 0 ∧ σ₁ < 0 ∧ σ₂ < 0 ∧ 1 < σ₁ * σ₂ → σ₀ < 0 ∧ 1 < σ₁ * σ₂) ∧
      ∃ σ₀ σ₁ σ₂ : ℝ, (σ₀ < 0 ∧ 1 < σ₁ * σ₂) ∧ ¬(σ₁ < 0 ∧ σ₂ < 0) :=
  ⟨fun _ _ _ h ↦ ⟨h.1, h.2.2.2⟩, -1, 2, 1, by norm_num⟩

/-- The integrated phase `t / 2 + sin t * cos t / 2 = ∫_0^t cos² s ds`. -/
noncomputable def grauParticularPhase (t : ℝ) : ℝ := t / 2 + Real.sin t * Real.cos t / 2
/-- Unfolded formula for `grauParticularPhase`. -/
theorem grauParticularPhase_def (t : ℝ) :
    grauParticularPhase t = t / 2 + Real.sin t * Real.cos t / 2 := by rfl
@[simp, grind =] theorem grauParticularPhase_apply (t : ℝ) :
    grauParticularPhase t = t / 2 + Real.sin t * Real.cos t / 2 := by rfl

/-- Derivative `θ'(t) = cos² t` of `grauParticularPhase`. -/
theorem hasDerivAt_grauParticularPhase (t : ℝ) :
    HasDerivAt grauParticularPhase (Real.cos t ^ 2) t :=
  (((hasDerivAt_id t).div_const 2).add
    (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const 2)).congr_deriv
    (by linear_combination -(Real.sin_sq_add_cos_sq t) / 2)

/-- The closed-form trajectory `x(t)` for `grauMatrix (-1) (-2) (-1) (fun s ↦ -cos² s)` with
initial condition `x 0 = ![0, 1]`. -/
noncomputable def grauParticularSol (t : ℝ) : Fin 2 → ℝ :=
  ![-Real.exp (-t) * Real.sin (grauParticularPhase t),
    Real.exp (-t) * (Real.cos (grauParticularPhase t) - Real.sin (grauParticularPhase t))]
/-- Unfolded vector formula for `grauParticularSol`. -/
theorem grauParticularSol_def (t : ℝ) :
    grauParticularSol t = ![-Real.exp (-t) * Real.sin (grauParticularPhase t),
      Real.exp (-t) * (Real.cos (grauParticularPhase t) - Real.sin (grauParticularPhase t))] := by
  rfl
@[simp, grind =] theorem grauParticularSol_apply (t : ℝ) (i : Fin 2) :
    grauParticularSol t i =
      if i = 0 then -Real.exp (-t) * Real.sin (grauParticularPhase t)
      else Real.exp (-t) *
        (Real.cos (grauParticularPhase t) - Real.sin (grauParticularPhase t)) := by
  fin_cases i <;> rfl

/-- `π`-periodicity of `t ↦ -cos² t`. -/
theorem periodic_neg_cos_sq : Function.Periodic (fun t : ℝ ↦ -Real.cos t ^ 2) Real.pi := by
  intro t; simp [Real.cos_add_pi]

/-- Initial value `grauParticularSol 0 = ![0, 1]`. -/
theorem grauParticularSol_zero : grauParticularSol 0 = ![0, 1] := by ext i; fin_cases i <;> simp

/-- `grauParticularSol` solves `x'(t) = grauMatrix (-1) (-2) (-1) (-cos²) t *ᵥ x(t)` on `ℝ`. -/
theorem hasDerivAt_grauParticularSol (t : ℝ) :
    HasDerivAt grauParticularSol
      (grauMatrix (-1) (-2) (-1) (fun s ↦ -Real.cos s ^ 2) t *ᵥ grauParticularSol t) t := by
  rw [hasDerivAt_pi]; intro i
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have hθ := hasDerivAt_grauParticularPhase t
  fin_cases i
  · refine ((hexp.neg.mul hθ.sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      grauMatrix_apply, ↓reduceIte, one_ne_zero, grauParticularSol_apply, grauParticularPhase_apply,
      Pi.neg_apply]
    ring
  · refine ((hexp.mul (hθ.cos.sub hθ.sin)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      grauMatrix_apply, one_ne_zero, ↓reduceIte, grauParticularSol_apply, grauParticularPhase_apply,
      Pi.sub_apply]
    ring

/-- Identification of `grauParticularSol t` with `NormedSpace.exp (matrixPrimitive ... 0 t)` and
`TauCeti.dysonSeriesLeft` applied to `![0, 1]`. -/
theorem grauParticularSol_eq_exp_matrixPrimitive_mulVec (t : ℝ) :
    grauParticularSol t =
      NormedSpace.exp (matrixPrimitive (grauMatrix (-1) (-2) (-1) (fun s ↦ -Real.cos s ^ 2)) 0 t)
        *ᵥ ![0, 1] ∧
      grauParticularSol t =
        TauCeti.dysonSeriesLeft (grauMatrix (-1) (-2) (-1) (fun s ↦ -Real.cos s ^ 2)) t
          *ᵥ ![0, 1] := by
  have ha : Continuous fun s : ℝ ↦ -Real.cos s ^ 2 := by fun_prop
  have hprim := eq_exp_matrixPrimitive_mulVec (continuous_grauMatrix (-1) (-2) (-1) ha)
    (commute_grauMatrix_matrixPrimitive (-1) (-2) (-1) ha) grauParticularSol_zero
    hasDerivAt_grauParticularSol t
  refine ⟨hprim, ?_⟩
  rw [hprim, exp_matrixPrimitive_zero_eq_dysonSeriesLeft (continuous_grauMatrix (-1) (-2) (-1) ha)
    (commute_grauMatrix_matrixPrimitive (-1) (-2) (-1) ha) t]

/-- The complex Floquet exponents of `grauMatrix (-1) (-2) (-1) (fun s ↦ -cos² s)` over period `π`
are `-1 ± (1 / 2) * Complex.I`. -/
theorem isRoot_charpoly_grauAverageMatrix_particular_iff (lam : ℂ) :
    ((grauAverageMatrix (-1) (-2) (-1) (fun s ↦ -Real.cos s ^ 2) Real.pi).map
        Complex.ofReal).charpoly.IsRoot lam ↔
      lam = -1 + (1 / 2 : ℂ) * Complex.I ∨ lam = -1 - (1 / 2 : ℂ) * Complex.I := by
  have ha : Continuous fun s : ℝ ↦ -Real.cos s ^ 2 := by fun_prop
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hint_cos : ∫ s in (0 : ℝ)..Real.pi, Real.cos s ^ 2 = Real.pi / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_grauParticularPhase s)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos s ^ 2).intervalIntegrable 0 Real.pi)]; simp
  have hint : ∫ s in (0 : ℝ)..Real.pi, -Real.cos s ^ 2 = -(Real.pi / 2) := by
    rw [intervalIntegral.integral_neg, hint_cos]
  have hδ : (-Complex.I) ^ 2 = ((1 - (-2 : ℝ) * (-1) : ℝ) : ℂ) := by norm_num [Complex.I_sq]
  rw [isRoot_charpoly_grauAverageMatrix_complex_iff (-1) (-2) (-1) ha hpi hδ lam, hint]
  have hpiℂ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi
  have hval : (1 / (Real.pi : ℂ)) * (-Complex.I) * ((-(Real.pi / 2) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.I := by push_cast; field_simp [hpiℂ]
  rw [hval]; norm_num

end GrauSystem

/-! ### Scalar Second-Order Reduction, Gaussian `erfi` Solution, and Oscillators -/

section SecondOrderReduction

/-- The logarithmic-shift coefficient `s(t) = β a₁₂(t) + a₁₂'(t) / a₁₂(t)`. -/
noncomputable def planarLogShift (β : ℝ) (a₁₂ a₁₂' : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * a₁₂ t + a₁₂' t / a₁₂ t
/-- Unfolded formula for `planarLogShift`. -/
theorem planarLogShift_def (β : ℝ) (a₁₂ a₁₂' : ℝ → ℝ) (t : ℝ) :
    planarLogShift β a₁₂ a₁₂' t = β * a₁₂ t + a₁₂' t / a₁₂ t := by rfl
@[simp, grind =] theorem planarLogShift_apply (β : ℝ) (a₁₂ a₁₂' : ℝ → ℝ) (t : ℝ) :
    planarLogShift β a₁₂ a₁₂' t = β * a₁₂ t + a₁₂' t / a₁₂ t := by rfl

/-- Global equivalence between `![x' t, y' t] = planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t]`
and the eliminated scalar second-order linear ODE for `x(t)` when `∀ t, a₁₂ t ≠ 0`. -/
theorem forall_planarCommMatrix_mulVec_iff_secondOrder {α β : ℝ}
    {a₁₁ a₁₁' a₁₂ a₁₂' x x' x'' y y' : ℝ → ℝ} (ha₁₂ : ∀ t, a₁₂ t ≠ 0)
    (ha₁₁_d : ∀ t, HasDerivAt a₁₁ (a₁₁' t) t) (ha₁₂_d : ∀ t, HasDerivAt a₁₂ (a₁₂' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (x'' t) t)
    (hy : ∀ t, HasDerivAt y (y' t) t) :
    (∀ t, ![x' t, y' t] = planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t]) ↔
      (∀ t, y t = (x' t - a₁₁ t * x t) / a₁₂ t) ∧
        ∀ t, x'' t - (2 * a₁₁ t + planarLogShift β a₁₂ a₁₂' t) * x' t +
          (a₁₁ t ^ 2 - α * a₁₂ t ^ 2 - a₁₁' t +
            a₁₁ t * planarLogShift β a₁₂ a₁₂' t) * x t = 0 := by
  constructor
  · intro hsys
    have h0 (t : ℝ) : x' t = a₁₁ t * x t + a₁₂ t * y t := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hsys t) 0
    have h1 (t : ℝ) : y' t = α * a₁₂ t * x t + (a₁₁ t + β * a₁₂ t) * y t := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hsys t) 1
    have hy_eq (t : ℝ) : y t = (x' t - a₁₁ t * x t) / a₁₂ t := by
      have ht0 := h0 t; have hne := ha₁₂ t; field_simp [hne]; linarith
    refine ⟨hy_eq, fun t ↦ ?_⟩
    have hrhs_d := ((ha₁₁_d t).mul (hx t)).add ((ha₁₂_d t).mul (hy t))
    have hx''_eq := (hx' t).unique (hrhs_d.congr_of_eventuallyEq (Filter.Eventually.of_forall h0))
    rw [hx''_eq, h1 t, hy_eq t, planarLogShift_apply]
    have hne := ha₁₂ t; field_simp [hne]; ring
  · rintro ⟨hy_eq, hode⟩ t
    have hne := ha₁₂ t
    have hquot_d : HasDerivAt (fun τ ↦ (x' τ - a₁₁ τ * x τ) / a₁₂ τ)
        (((x'' t - (a₁₁' t * x t + a₁₁ t * x' t)) * a₁₂ t -
          (x' t - a₁₁ t * x t) * a₁₂' t) / a₁₂ t ^ 2) t :=
      (((hx' t).sub ((ha₁₁_d t).mul (hx t))).div (ha₁₂_d t) hne)
    have hy' := (hy t).unique (hquot_d.congr_of_eventuallyEq (Filter.Eventually.of_forall hy_eq))
    have hx''_val : x'' t = (2 * a₁₁ t + planarLogShift β a₁₂ a₁₂' t) * x' t -
        (a₁₁ t ^ 2 - α * a₁₂ t ^ 2 - a₁₁' t +
          a₁₁ t * planarLogShift β a₁₂ a₁₂' t) * x t := by linarith [hode t]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, planarCommMatrix_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_one, hy_eq t]
      field_simp [hne]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, planarCommMatrix_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
      rw [hy', hx''_val, hy_eq t, planarLogShift_apply]; field_simp [hne]; ring

/-- Constructive planar lift from a scalar solution of the eliminated second-order linear ODE to a
differentiable companion component `y` solving `(x, y)' = A(t) (x, y)` on `ℝ`. -/
theorem exists_hasDerivAt_planarCommMatrix_of_secondOrder {α β : ℝ}
    {a₁₁ a₁₁' a₁₂ a₁₂' x x' x'' : ℝ → ℝ} (ha₁₂ : ∀ t, a₁₂ t ≠ 0)
    (ha₁₁_d : ∀ t, HasDerivAt a₁₁ (a₁₁' t) t) (ha₁₂_d : ∀ t, HasDerivAt a₁₂ (a₁₂' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, x'' t - (2 * a₁₁ t + planarLogShift β a₁₂ a₁₂' t) * x' t +
      (a₁₁ t ^ 2 - α * a₁₂ t ^ 2 - a₁₁' t +
        a₁₁ t * planarLogShift β a₁₂ a₁₂' t) * x t = 0) :
    let y := fun t ↦ (x' t - a₁₁ t * x t) / a₁₂ t
    Differentiable ℝ y ∧
      ∀ t, HasDerivAt (fun τ ↦ ![x τ, y τ])
        (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t]) t := by
  intro y
  have hy_d (t : ℝ) : HasDerivAt y (((x'' t - (a₁₁' t * x t + a₁₁ t * x' t)) * a₁₂ t -
      (x' t - a₁₁ t * x t) * a₁₂' t) / a₁₂ t ^ 2) t :=
    ((hx' t).sub ((ha₁₁_d t).mul (hx t))).div (ha₁₂_d t) (ha₁₂ t)
  refine ⟨fun t ↦ (hy_d t).differentiableAt, fun t ↦ ?_⟩
  have hvec := (forall_planarCommMatrix_mulVec_iff_secondOrder ha₁₂ ha₁₁_d ha₁₂_d hx hx' hy_d).2
    ⟨fun _ ↦ rfl, hode⟩ t
  rw [← hvec, hasDerivAt_pi]; intro i; fin_cases i
  · simpa using hx t
  · simpa using hy_d t

/-- The imaginary error function `erfi(t) = Re(-i * erf(i * t))` defined via `Complex.erf`. -/
noncomputable def gaussianErfi (t : ℝ) : ℝ :=
  (-Complex.I * Complex.erf (Complex.I * (t : ℂ))).re

/-- Defining real-part formula for `gaussianErfi` in terms of `Complex.erf`. -/
theorem gaussianErfi_def (t : ℝ) :
    gaussianErfi t = (-Complex.I * Complex.erf (Complex.I * (t : ℂ))).re := by rfl

@[simp, grind =] theorem gaussianErfi_zero : gaussianErfi 0 = 0 := by simp [gaussianErfi_def]

private lemma neg_I_mul_erf_eq_integral (t : ℝ) :
    -Complex.I * Complex.erf (Complex.I * (t : ℂ)) =
      (((2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..t, Real.exp (s ^ 2) : ℝ) : ℂ) := by
  let D : ℝ → ℂ := fun τ ↦ -Complex.I * Complex.erf (Complex.I * (τ : ℂ)) -
    (((2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..τ, Real.exp (s ^ 2) : ℝ) : ℂ)
  have hD (τ : ℝ) : HasDerivAt D 0 τ := by
    have harg : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I
    have h1 : HasDerivAt (fun u : ℝ ↦ -Complex.I * Complex.erf (Complex.I * (u : ℂ)))
        (((2 / Real.sqrt Real.pi) * Real.exp (τ ^ 2) : ℝ) : ℂ) τ := by
      refine (((Complex.hasDerivAt_erf (Complex.I * (τ : ℂ))).comp τ harg).const_mul
        (-Complex.I)).congr_deriv ?_
      have hi : -Complex.I * ((2 / Real.sqrt Real.pi : ℂ) *
          Complex.exp (-(Complex.I * (τ : ℂ)) ^ 2) * Complex.I) =
          (2 / Real.sqrt Real.pi : ℂ) * Complex.exp ((τ : ℂ) ^ 2) := by
        have hsq : -(Complex.I * (τ : ℂ)) ^ 2 = (τ : ℂ) ^ 2 := by
          rw [mul_pow, Complex.I_sq]; ring
        rw [hsq]
        calc -Complex.I * ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp ((τ : ℂ) ^ 2) * Complex.I)
            = -(Complex.I * Complex.I) *
                ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp ((τ : ℂ) ^ 2)) := by ring
          _ = (2 / Real.sqrt Real.pi : ℂ) * Complex.exp ((τ : ℂ) ^ 2) := by
                rw [Complex.I_mul_I, neg_neg, one_mul]
      rw [hi]
      push_cast; rfl
    have h2 : HasDerivAt
        (fun u : ℝ ↦ (((2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..u, Real.exp (s ^ 2) : ℝ) : ℂ))
        (((2 / Real.sqrt Real.pi) * Real.exp (τ ^ 2) : ℝ) : ℂ) τ :=
      ((((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).integral_hasStrictDerivAt 0
        τ).hasDerivAt).const_mul (2 / Real.sqrt Real.pi)).ofReal_comp
    simpa only [D, sub_self] using h1.fun_sub h2
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hD τ).differentiableAt)
    (fun τ ↦ (hD τ).deriv) t 0
  rw [show D 0 = 0 by simp [D]] at hconst
  exact sub_eq_zero.mp hconst

/-- Complex-valued imaginary error-function identity
`(gaussianErfi t : ℂ) = -Complex.I * Complex.erf (Complex.I * t)`. -/
theorem gaussianErfi_eq_neg_I_mul_erf (t : ℝ) :
    (gaussianErfi t : ℂ) = -Complex.I * Complex.erf (Complex.I * (t : ℂ)) := by
  rw [gaussianErfi_def, neg_I_mul_erf_eq_integral, Complex.ofReal_re]

/-- Integral representation `gaussianErfi t = (2 / √π) * ∫_0^t exp(s²) ds`. -/
theorem gaussianErfi_eq_integral (t : ℝ) :
    gaussianErfi t = (2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..t, Real.exp (s ^ 2) := by
  rw [gaussianErfi_def, neg_I_mul_erf_eq_integral, Complex.ofReal_re]

/-- Derivative `erfi'(t) = (2 / √π) exp(t²)` of `gaussianErfi`. -/
theorem hasDerivAt_gaussianErfi (t : ℝ) :
    HasDerivAt gaussianErfi ((2 / Real.sqrt Real.pi) * Real.exp (t ^ 2)) t := by
  rw [funext gaussianErfi_eq_integral]
  exact (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).integral_hasStrictDerivAt 0
    t).hasDerivAt).const_mul (2 / Real.sqrt Real.pi)

/-- Rescaled integral identity `(√π / 2) * gaussianErfi t = ∫_0^t exp(s²) ds`. -/
theorem sqrt_pi_div_two_mul_gaussianErfi (t : ℝ) :
    Real.sqrt Real.pi / 2 * gaussianErfi t = ∫ s in 0..t, Real.exp (s ^ 2) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [gaussianErfi_eq_integral]; field_simp [hsqrt]

/-- Diagonal coefficient `a₁₁(t) = -(1 / 2) s(t)` associated with `a₁₂(t) = exp(t²)`. -/
noncomputable def gaussianCoeff11 (β t : ℝ) : ℝ :=
  -(1 / 2) * planarLogShift β (fun s ↦ Real.exp (s ^ 2)) (fun s ↦ 2 * s * Real.exp (s ^ 2)) t
/-- Unfolded formula for `gaussianCoeff11`. -/
theorem gaussianCoeff11_def (β t : ℝ) :
    gaussianCoeff11 β t = -(1 / 2) *
      planarLogShift β (fun s ↦ Real.exp (s ^ 2)) (fun s ↦ 2 * s * Real.exp (s ^ 2)) t := by rfl
@[simp, grind =] theorem gaussianCoeff11_apply (β t : ℝ) :
    gaussianCoeff11 β t = -(β / 2) * Real.exp (t ^ 2) - t := by
  rw [gaussianCoeff11_def, planarLogShift_apply]
  have hexp : Real.exp (t ^ 2) ≠ 0 := Real.exp_ne_zero (t ^ 2)
  field_simp [hexp]; ring

/-- Closed-form scalar solution `x(t)` for `a₁₁ = gaussianCoeff11 β` and `a₁₂(t) = exp(t²)` when
`0 < 4 * α + β ^ 2`. -/
noncomputable def gaussianSecondOrderSol (α β t : ℝ) : ℝ :=
  (1 / (2 * planarGamma α β)) * Real.exp (-(t ^ 2) / 2) *
    (2 * planarGamma α β *
        Real.cosh (planarGamma α β / 2 * Real.sqrt Real.pi * gaussianErfi t) -
      β * Real.sinh (planarGamma α β / 2 * Real.sqrt Real.pi * gaussianErfi t))
/-- Unfolded closed-form formula for `gaussianSecondOrderSol`. -/
theorem gaussianSecondOrderSol_def (α β t : ℝ) :
    gaussianSecondOrderSol α β t =
      (1 / (2 * planarGamma α β)) * Real.exp (-(t ^ 2) / 2) *
        (2 * planarGamma α β *
            Real.cosh (planarGamma α β / 2 * Real.sqrt Real.pi * gaussianErfi t) -
          β * Real.sinh (planarGamma α β / 2 * Real.sqrt Real.pi * gaussianErfi t)) := by rfl
@[simp, grind =] theorem gaussianSecondOrderSol_zero {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) :
    gaussianSecondOrderSol α β 0 = 1 := by
  have hγ : planarGamma α β ≠ 0 := ((planarGamma_pos_iff α β).2 hΔ).ne'
  rw [gaussianSecondOrderSol_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one, gaussianErfi_zero, mul_zero, Real.cosh_zero, Real.sinh_zero, sub_zero]
  field_simp [hγ]

/-- Identification of `gaussianSecondOrderSol` with the first coordinate of
`planarFundMatrix α β (gaussianCoeff11 β) (fun s ↦ exp(s²)) 0 t *ᵥ ![1, 0]` when
`0 < 4 * α + β ^ 2`. -/
theorem gaussianSecondOrderSol_eq_planarFundMatrix_mulVec {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    (t : ℝ) :
    gaussianSecondOrderSol α β t =
      (planarFundMatrix α β (gaussianCoeff11 β) (fun s ↦ Real.exp (s ^ 2)) 0 t *ᵥ ![1, 0]) 0 := by
  have ha₁₁ : Continuous (gaussianCoeff11 β) := by rw [funext (gaussianCoeff11_apply β)]; fun_prop
  have ha₁₂ : Continuous fun s : ℝ ↦ Real.exp (s ^ 2) := by fun_prop
  rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
    exp_planarCommMatrix_of_pos hΔ]
  set g : ℝ := ∫ s in 0..t, Real.exp (s ^ 2)
  have hf : ∫ s in 0..t, gaussianCoeff11 β s = -(β / 2) * g - t ^ 2 / 2 := by
    have hcongr : (∫ s in 0..t, gaussianCoeff11 β s) =
        ∫ s in 0..t, (-(β / 2) * Real.exp (s ^ 2) - s) :=
      intervalIntegral.integral_congr fun s _ ↦ gaussianCoeff11_apply β s
    have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by rw [integral_id]; ring
    rw [hcongr, intervalIntegral.integral_sub (ha₁₂.intervalIntegrable 0 t |>.const_mul _)
      (continuous_id'.intervalIntegrable 0 t), intervalIntegral.integral_const_mul, hid]
  have hf_add : (∫ s in 0..t, gaussianCoeff11 β s) + β / 2 * g = -(t ^ 2) / 2 := by rw [hf]; ring
  have hg_erfi : planarGamma α β * g =
      planarGamma α β / 2 * Real.sqrt Real.pi * gaussianErfi t := by
    dsimp only [g]; rw [← sqrt_pi_div_two_mul_gaussianErfi t]; ring
  have hγ : planarGamma α β ≠ 0 := ((planarGamma_pos_iff α β).2 hΔ).ne'
  rw [hf_add, hg_erfi, gaussianSecondOrderSol_def]
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
    mul_zero, add_zero, planarTracelessGen_apply, ↓reduceIte, smul_eq_mul]
  field_simp [hγ]; ring

/-- `gaussianSecondOrderSol` is twice differentiable on `ℝ` and solves both the eliminated
second-order ODE for `a₁₁ = gaussianCoeff11 β`, `a₁₂(t) = exp(t²)` and its normal form
`x''(t) + (1 - t² - ((4 α + β²) / 4) exp(2 t²)) x(t) = 0` when `0 < 4 * α + β ^ 2`. -/
theorem exists_hasDerivAt_gaussianSecondOrderSol {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) :
    ∃ x' x'' : ℝ → ℝ,
      (∀ t, HasDerivAt (gaussianSecondOrderSol α β) (x' t) t) ∧
      (∀ t, HasDerivAt x' (x'' t) t) ∧
      (∀ t, x'' t -
        (2 * gaussianCoeff11 β t +
          planarLogShift β (fun s ↦ Real.exp (s ^ 2)) (fun s ↦ 2 * s * Real.exp (s ^ 2)) t) *
          x' t +
        (gaussianCoeff11 β t ^ 2 - α * Real.exp (t ^ 2) ^ 2 - (-β * t * Real.exp (t ^ 2) - 1) +
          gaussianCoeff11 β t *
            planarLogShift β (fun s ↦ Real.exp (s ^ 2)) (fun s ↦ 2 * s * Real.exp (s ^ 2)) t) *
          gaussianSecondOrderSol α β t = 0) ∧
      ∀ t, x'' t + (1 - t ^ 2 - (4 * α + β ^ 2) / 4 * Real.exp (2 * t ^ 2)) *
        gaussianSecondOrderSol α β t = 0 := by
  let a₁₁ : ℝ → ℝ := gaussianCoeff11 β
  let a₁₁' : ℝ → ℝ := fun t ↦ -β * t * Real.exp (t ^ 2) - 1
  let a₁₂ : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2)
  let a₁₂' : ℝ → ℝ := fun t ↦ 2 * t * Real.exp (t ^ 2)
  have ha₁₂_d (t : ℝ) : HasDerivAt a₁₂ (a₁₂' t) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact hsq.exp.congr_deriv (by dsimp [a₁₂']; ring)
  have ha₁₁_d (t : ℝ) : HasDerivAt a₁₁ (a₁₁' t) t := by
    rw [show a₁₁ = fun s ↦ -(β / 2) * Real.exp (s ^ 2) - s from funext (gaussianCoeff11_apply β)]
    exact (((ha₁₂_d t).const_mul (-(β / 2))).sub (hasDerivAt_id t)).congr_deriv (by
      dsimp [a₁₂', a₁₁']; ring)
  have ha₁₁_c : Continuous a₁₁ := Differentiable.continuous fun t ↦ (ha₁₁_d t).differentiableAt
  have ha₁₂_c : Continuous a₁₂ := Differentiable.continuous fun t ↦ (ha₁₂_d t).differentiableAt
  let X : ℝ → Fin 2 → ℝ := fun t ↦ planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ ![1, 0]
  have hX (t : ℝ) := hasDerivAt_planarFundMatrix_mulVec α β ha₁₁_c ha₁₂_c 0 ![1, 0] t
  let y : ℝ → ℝ := fun t ↦ X t 1
  let x : ℝ → ℝ := gaussianSecondOrderSol α β
  have hx_eq (t : ℝ) : x t = X t 0 := gaussianSecondOrderSol_eq_planarFundMatrix_mulVec hΔ t
  let x' : ℝ → ℝ := fun t ↦ a₁₁ t * x t + a₁₂ t * y t
  let y' : ℝ → ℝ := fun t ↦ α * a₁₂ t * x t + (a₁₁ t + β * a₁₂ t) * y t
  have hx_d (t : ℝ) : HasDerivAt x (x' t) t :=
    (((hasDerivAt_pi.1 (hX t)) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hx_eq)).congr_deriv
      (by dsimp [x']; rw [hx_eq t]; simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hy_d (t : ℝ) : HasDerivAt y (y' t) t :=
    ((hasDerivAt_pi.1 (hX t)) 1).congr_deriv
      (by dsimp [y']; rw [hx_eq t]; simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  let x'' : ℝ → ℝ := fun t ↦ a₁₁' t * x t + a₁₁ t * x' t + (a₁₂' t * y t + a₁₂ t * y' t)
  have hx'_d (t : ℝ) : HasDerivAt x' (x'' t) t :=
    ((ha₁₁_d t).mul (hx_d t)).add ((ha₁₂_d t).mul (hy_d t))
  have hsys (t : ℝ) : ![x' t, y' t] = planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t] := by
    ext i; fin_cases i <;> simp [x', y', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hode := ((forall_planarCommMatrix_mulVec_iff_secondOrder
    (fun t ↦ Real.exp_ne_zero (t ^ 2)) ha₁₁_d ha₁₂_d hx_d hx'_d hy_d).1 hsys).2
  refine ⟨x', x'', hx_d, hx'_d, hode, fun t ↦ ?_⟩
  have ht := hode t
  dsimp only [a₁₁, a₁₂, a₁₂', a₁₁', x] at ht
  rw [gaussianCoeff11_apply, planarLogShift_apply,
    mul_div_cancel_right₀ (2 * t) (Real.exp_ne_zero (t ^ 2))] at ht
  rw [show Real.exp (2 * t ^ 2) = Real.exp (t ^ 2) ^ 2 by rw [← Real.exp_nat_mul, Nat.cast_ofNat]]
  linear_combination ht

/-- Algebraic reduction of the eliminated second-order linear differential operator at
`a₁₁(t) = -β a₁₂(t)` and `a₁₁'(t) = -β a₁₂'(t)` when `a₁₂ t ≠ 0`. -/
theorem parametricOscillator_lhs_eq {α β : ℝ} {a₁₁ a₁₁' a₁₂ a₁₂' x x' x'' : ℝ → ℝ} {t : ℝ}
    (ha₁₂ : a₁₂ t ≠ 0) (ha₁₁ : a₁₁ t = -β * a₁₂ t) (ha₁₁' : a₁₁' t = -β * a₁₂' t) :
    x'' t - (2 * a₁₁ t + planarLogShift β a₁₂ a₁₂' t) * x' t +
      (a₁₁ t ^ 2 - α * a₁₂ t ^ 2 - a₁₁' t +
        a₁₁ t * planarLogShift β a₁₂ a₁₂' t) * x t =
      x'' t + (β * a₁₂ t - a₁₂' t / a₁₂ t) * x' t - α * a₁₂ t ^ 2 * x t := by
  rw [ha₁₁, ha₁₁', planarLogShift_apply]; field_simp [ha₁₂]; ring

/-- Equivalence between the planar commuting system with `a₁₁(t) = -β a₁₂(t)` and the parametric
oscillator `x''(t) + (β a₁₂(t) - a₁₂'(t) / a₁₂(t)) x'(t) - α a₁₂(t)² x(t) = 0` when `a₁₂` vanishes
nowhere. -/
theorem forall_planarCommMatrix_parametricOscillator_iff {α β : ℝ}
    {a₁₂ a₁₂' x x' x'' y y' : ℝ → ℝ} (ha₁₂ : ∀ t, a₁₂ t ≠ 0)
    (ha₁₂_d : ∀ t, HasDerivAt a₁₂ (a₁₂' t) t) (hx : ∀ t, HasDerivAt x (x' t) t)
    (hx' : ∀ t, HasDerivAt x' (x'' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) :
    (∀ t, ![x' t, y' t] = planarCommMatrix α β (-β * a₁₂ t) (a₁₂ t) *ᵥ ![x t, y t]) ↔
      (∀ t, y t = (x' t + β * a₁₂ t * x t) / a₁₂ t) ∧
        ∀ t, x'' t + (β * a₁₂ t - a₁₂' t / a₁₂ t) * x' t - α * a₁₂ t ^ 2 * x t = 0 := by
  have ha₁₁_d (t : ℝ) : HasDerivAt (fun s ↦ -β * a₁₂ s) (-β * a₁₂' t) t :=
    (ha₁₂_d t).const_mul (-β)
  rw [forall_planarCommMatrix_mulVec_iff_secondOrder ha₁₂ ha₁₁_d ha₁₂_d hx hx' hy]
  refine and_congr (forall_congr' fun t ↦ by ring_nf) (forall_congr' fun t ↦ ?_)
  rw [parametricOscillator_lhs_eq (a₁₁ := fun s ↦ -β * a₁₂ s) (a₁₁' := fun s ↦ -β * a₁₂' s)
    (ha₁₂ t) rfl rfl]

/-- Algebraic specialization of the parametric oscillator operator at `α = -1, β = ν / ω,
a₁₂ = ω` (`ω ≠ 0`) to `x''(t) + ν x'(t) + ω² x(t)`. -/
theorem dampedOscillator_lhs_eq {ν ω : ℝ} (hω : ω ≠ 0) (x x' x'' : ℝ → ℝ) (t : ℝ) :
    x'' t + ((ν / ω) * ω - 0 / ω) * x' t - (-1) * ω ^ 2 * x t =
      x'' t + ν * x' t + ω ^ 2 * x t := by
  field_simp [hω]; ring

/-- Equivalence between `![x' t, y' t] = planarCommMatrix (-1) (ν / ω) (-ν) ω *ᵥ ![x t, y t]` and
the damped harmonic oscillator `x''(t) + ν x'(t) + ω² x(t) = 0` when `ω ≠ 0`. -/
theorem forall_planarCommMatrix_dampedOscillator_iff {ν ω : ℝ} (hω : ω ≠ 0)
    {x x' x'' y y' : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
    (hx' : ∀ t, HasDerivAt x' (x'' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) :
    (∀ t, ![x' t, y' t] = planarCommMatrix (-1) (ν / ω) (-ν) ω *ᵥ ![x t, y t]) ↔
      (∀ t, y t = (x' t + ν * x t) / ω) ∧
        ∀ t, x'' t + ν * x' t + ω ^ 2 * x t = 0 := by
  have h11 : -(ν / ω) * ω = -ν := by field_simp [hω]
  have h11' : (ν / ω) * ω = ν := by field_simp [hω]
  have hiff := forall_planarCommMatrix_parametricOscillator_iff (α := -1) (β := ν / ω)
    (a₁₂ := fun _ ↦ ω) (a₁₂' := fun _ ↦ 0) (fun _ ↦ hω) (fun t ↦ hasDerivAt_const t ω) hx hx' hy
  rw [h11] at hiff; rw [hiff]
  exact and_congr (forall_congr' fun t ↦ by rw [h11'])
    (forall_congr' fun t ↦ by rw [dampedOscillator_lhs_eq hω])

/-- Every global solution of the damped harmonic oscillator `x''(t) + ν x'(t) + ω² x(t) = 0` with
`0 < ν` and `0 < ω` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_of_dampedOscillator {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω)
    {x x' x'' : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, x'' t + ν * x' t + ω ^ 2 * x t = 0) :
    Filter.Tendsto x Filter.atTop (𝓝 0) := by
  have hω_ne : ω ≠ 0 := hω.ne'
  have hode_gen (t : ℝ) : x'' t -
      (2 * (-ν) + planarLogShift (ν / ω) (fun _ ↦ ω) (fun _ ↦ 0) t) * x' t +
      ((-ν) ^ 2 - (-1) * ω ^ 2 - 0 +
        (-ν) * planarLogShift (ν / ω) (fun _ ↦ ω) (fun _ ↦ 0) t) * x t = 0 := by
    rw [planarLogShift_apply]; convert hode t using 1; field_simp [hω_ne]; ring
  have hlift := (exists_hasDerivAt_planarCommMatrix_of_secondOrder (α := -1) (β := ν / ω)
    (a₁₁ := fun _ ↦ -ν) (a₁₁' := fun _ ↦ 0) (a₁₂ := fun _ ↦ ω) (a₁₂' := fun _ ↦ 0)
    (fun _ ↦ hω_ne) (fun t ↦ hasDerivAt_const t (-ν)) (fun t ↦ hasDerivAt_const t ω)
    hx hx' hode_gen).2
  let y₀ : ℝ := (x' 0 + ν * x 0) / ω
  have htraj (t : ℝ) : ![x t, (x' t - (-ν) * x t) / ω] =
      planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t *ᵥ ![x 0, y₀] := by
    refine eq_planarFundMatrix_mulVec (-1) (ν / ω) continuous_const continuous_const ?_ hlift t
    ext i; fin_cases i <;> simp [y₀, sub_neg_eq_add]
  have hΦ_eq (t : ℝ) : planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t =
      NormedSpace.exp (planarCommMatrix (-1) (ν / ω) (-ν * t) (ω * t)) := by
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous (-1) (ν / ω)
      continuous_const continuous_const 0 t]; simp [mul_comm]
  have hexp_decay {r : ℝ} (hr : r < 0) :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (r * t)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hr)
  have hΦ_ij (i j : Fin 2) : Filter.Tendsto
      (fun t : ℝ ↦ planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t i j)
      Filter.atTop (𝓝 0) := by
    have hpref (t : ℝ) : -ν * t + (ν / ω) / 2 * (ω * t) = -(ν / 2) * t := by
      field_simp [hω_ne]; ring
    rcases lt_trichotomy (4 * (-1 : ℝ) + (ν / ω) ^ 2) 0 with hneg | hzero | hpos
    · have h1 := hexp_decay (r := -(ν / 2)) (by linarith)
      refine squeeze_zero_norm (a := fun t : ℝ ↦ Real.exp (-(ν / 2) * t) *
        (1 + 1 / planarOmega (-1) (ν / ω) * |planarTracelessGen (-1) (ν / ω) i j|))
        (fun t ↦ ?_) (by simpa using h1.mul_const _)
      have hω₀ : 0 < planarOmega (-1) (ν / ω) := (planarOmega_pos_iff (-1) (ν / ω)).2 hneg
      rw [hΦ_eq t, exp_planarCommMatrix_of_neg hneg, hpref t]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; gcongr; refine (abs_add_le _ _).trans ?_
      have hone : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp
      have hcos_le : |Real.cos (planarOmega (-1) (ν / ω) * (ω * t)) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) hone (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      have hsin_le : |Real.sin (planarOmega (-1) (ν / ω) * (ω * t)) /
          planarOmega (-1) (ν / ω) * planarTracelessGen (-1) (ν / ω) i j| ≤
          1 / planarOmega (-1) (ν / ω) * |planarTracelessGen (-1) (ν / ω) i j| := by
        rw [abs_mul, abs_div, abs_of_pos hω₀]; gcongr; exact Real.abs_sin_le_one _
      linarith
    · have h0 := hexp_decay (r := -(ν / 2)) (by linarith)
      have h1 : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-(ν / 2) * t)) Filter.atTop (𝓝 0) := by
        have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Filter.tendsto_id.const_mul_atTop (half_pos hν))).const_mul (2 / ν)
        rw [mul_zero] at hmul; refine hmul.congr fun t ↦ ?_
        simp only [Function.comp_apply, pow_one, id_eq]
        rw [show -(ν / 2 * t) = -(ν / 2) * t by ring]; field_simp [hν.ne']
      let c₀ : ℝ := if i = j then 1 else 0
      let c₁ : ℝ := if i = 0 then (if j = 0 then -(ν / ω) / 2 * ω else ω)
        else (if j = 0 then -(ν / ω) ^ 2 / 4 * ω else (ν / ω) / 2 * ω)
      have hform : (fun t ↦ planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t i j) =
          fun t ↦ Real.exp (-(ν / 2) * t) * c₀ + (t * Real.exp (-(ν / 2) * t)) * c₁ := by
        ext t; dsimp only [c₀, c₁]; rw [hΦ_eq t, exp_planarCommMatrix_of_eq_zero hzero, hpref t]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
            ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul] <;> ring
      rw [hform]; simpa only [zero_mul, add_zero] using (h0.mul_const c₀).add (h1.mul_const c₁)
    · set γ := planarGamma (-1) (ν / ω)
      have hγ_pos : 0 < γ := (planarGamma_pos_iff (-1) (ν / ω)).2 hpos
      have hγ_sq : (γ * ω) ^ 2 < (ν / 2) ^ 2 := by
        have hsq := planarGamma_sq (α := -1) (β := ν / ω) hpos.le
        have hcalc : (γ * ω) ^ 2 = ν ^ 2 / 4 - ω ^ 2 := by
          rw [mul_pow, hsq]; field_simp [hω_ne]; ring
        nlinarith [sq_pos_of_pos hω]
      have hγω_lt : γ * ω < ν / 2 := by nlinarith [sq_nonneg (γ * ω - ν / 2), mul_pos hγ_pos hω]
      have hp := hexp_decay (r := γ * ω - ν / 2) (by linarith)
      have hm := hexp_decay (r := -γ * ω - ν / 2) (by nlinarith [mul_pos hγ_pos hω])
      let cpos : ℝ :=
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + planarTracelessGen (-1) (ν / ω) i j / γ) / 2
      let cneg : ℝ :=
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j - planarTracelessGen (-1) (ν / ω) i j / γ) / 2
      have hform : (fun t ↦ planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t i j) =
          fun t ↦ Real.exp ((γ * ω - ν / 2) * t) * cpos +
            Real.exp ((-γ * ω - ν / 2) * t) * cneg := by
        ext t; dsimp only [cpos, cneg]
        have he1 : Real.exp ((γ * ω - ν / 2) * t) =
            Real.exp (-(ν / 2) * t) * Real.exp (γ * (ω * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp ((-γ * ω - ν / 2) * t) =
            Real.exp (-(ν / 2) * t) * Real.exp (-(γ * (ω * t))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hΦ_eq t, exp_planarCommMatrix_of_pos hpos, hpref t, he1, he2]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Real.cosh_eq, Real.sinh_eq, γ]
        ring
      rw [hform]; simpa only [zero_mul, add_zero] using (hp.mul_const cpos).add (hm.mul_const cneg)
  have hx_comp : x = fun t ↦
      planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t 0 0 * x 0 +
        planarFundMatrix (-1) (ν / ω) (fun _ ↦ -ν) (fun _ ↦ ω) 0 t 0 1 * y₀ := by
    ext t; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (htraj t) 0
  rw [hx_comp]; simpa using ((hΦ_ij 0 0).mul_const (x 0)).add ((hΦ_ij 0 1).mul_const y₀)

end SecondOrderReduction

/-! ### Real-Analytic Counterexample Witnesses -/

section ErratumWitnesses

/-- At `(σ₀, σ₁, σ₂) = (0, 0, 1)` (`σ₂ = 1 ≠ 0`) and `1`-periodic real-analytic `a(t) = 1`
(`T = 1 > 0`), evaluating `0 + (1 / 1) * √(1 - 0 * 1) * ∫_0^t 1 ds` at `t = 0` yields `0`, which
is not a root of `(grauAverageMatrix 0 0 1 (fun _ ↦ 1) 1).charpoly`. -/
theorem erratum4_eq39_counterexample :
    (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
    AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ ∧
    Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
    ¬ (grauAverageMatrix 0 0 1 (fun _ ↦ 1) 1).charpoly.IsRoot
      (0 + (1 / (1 : ℝ)) * Real.sqrt (1 - 0 * 1) * ∫ _ in (0 : ℝ)..0, (1 : ℝ)) := by
  refine ⟨one_ne_zero, zero_lt_one, analyticOnNhd_const, fun _ ↦ rfl, ?_⟩
  rw [isRoot_charpoly_grauAverageMatrix_real_iff 0 (by norm_num) continuous_const one_ne_zero]; simp

/-- For `α = 1, β = 0`, real-analytic `a₁₁ = 0, a₁₂ = 2`, and `x(t) = y(t) = exp(2 t)`, `(x, y)`
solves `![x' t, y' t] = planarCommMatrix 1 0 (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t]` on `ℝ`, yet at
`t = 0` replacing `-α a₁₂²` by `-α a₁₂` in the scalar second-order operator leaves residual
`2 * exp 0 ≠ 0`. -/
theorem erratum4_eq41_counterexample :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0; let a₁₂ : ℝ → ℝ := fun _ ↦ 2
    let x : ℝ → ℝ := fun t ↦ Real.exp (2 * t); let y : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    (AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧ ∀ t, a₁₂ t ≠ 0) ∧
      (∀ t, HasDerivAt (fun s ↦ ![x s, y s])
        (planarCommMatrix 1 0 (a₁₁ t) (a₁₂ t) *ᵥ ![x t, y t]) t) ∧
      deriv (deriv x) 0 - (2 * a₁₁ 0 + planarLogShift 0 a₁₂ (fun _ ↦ 0) 0) * deriv x 0 +
          (a₁₁ 0 ^ 2 - 1 * a₁₂ 0 - 0 + a₁₁ 0 * 0) * x 0 = 2 * Real.exp 0 ∧
      2 * Real.exp 0 ≠ 0 := by
  intro a₁₁ a₁₂ x y
  have hx_d (t : ℝ) : HasDerivAt x (2 * Real.exp (2 * t)) t :=
    (((hasDerivAt_id' t).const_mul 2).exp).congr_deriv (by ring)
  have hx_deriv : deriv x = fun t ↦ 2 * Real.exp (2 * t) := funext fun t ↦ (hx_d t).deriv
  have hx''_0 : deriv (deriv x) 0 = 4 * Real.exp 0 := by
    rw [hx_deriv]
    exact (((hx_d 0).const_mul 2).congr_deriv (by norm_num)).deriv
  refine ⟨⟨analyticOnNhd_const, analyticOnNhd_const, fun _ ↦ two_ne_zero⟩, fun t ↦ ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]; intro i
    fin_cases i <;>
      simpa [a₁₁, a₁₂, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx_d t
  · rw [hx''_0, hx_deriv]; simp only [a₁₁, a₁₂, x, planarLogShift_apply, mul_zero]; ring
  · positivity

/-- For `α = 1, β = 0` (`0 < 4 * 1 + 0 ^ 2`), `a₁₂(t) = exp(t²)`, and `a₁₁ = gaussianCoeff11 0`,
the `C²` function `x_lit(t) = (1 / (2 γ)) exp(2 γ cosh(...) - β sinh(...))` satisfies
`a₁₂ 0 ^ 2 = a₁₂ 0` and has nonzero second-order differential residual `exp 2 ≠ 0` at `t = 0`. -/
theorem erratum4_eq44_counterexample :
    let a₁₁ : ℝ → ℝ := gaussianCoeff11 0; let a₁₂ : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2)
    let x_lit : ℝ → ℝ := fun t ↦ (1 / (2 * planarGamma 1 0)) *
      Real.exp (2 * planarGamma 1 0 *
          Real.cosh (planarGamma 1 0 / 2 * Real.sqrt Real.pi * gaussianErfi t) -
        0 * Real.sinh (planarGamma 1 0 / 2 * Real.sqrt Real.pi * gaussianErfi t))
    (0 : ℝ) < 4 * 1 + 0 ^ 2 ∧ AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      ContDiff ℝ 2 x_lit ∧ a₁₂ 0 ^ 2 = a₁₂ 0 ∧
      deriv (deriv x_lit) 0 + (1 - 0 ^ 2 - 1 * a₁₂ 0 ^ 2) * x_lit 0 = Real.exp 2 ∧
      Real.exp 2 ≠ 0 := by
  intro a₁₁ a₁₂ x_lit
  have hγ : planarGamma 1 0 = 1 := by
    rw [planarGamma_def, show (4 * (1 : ℝ) + 0 ^ 2 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  let g : ℝ → ℝ := fun t ↦ ∫ s in 0..t, Real.exp (s ^ 2)
  have hg_d (t : ℝ) : HasDerivAt g (Real.exp (t ^ 2)) t :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).integral_hasStrictDerivAt 0
      t).hasDerivAt
  have hx_eq : x_lit = fun t ↦ (1 / 2 : ℝ) * Real.exp (2 * Real.cosh (g t)) := by
    ext t; dsimp only [x_lit, g]; rw [hγ]
    have harg : (1 : ℝ) / 2 * Real.sqrt Real.pi * gaussianErfi t = ∫ s in 0..t, Real.exp (s ^ 2) :=
      by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using sqrt_pi_div_two_mul_gaussianErfi t
    rw [harg]; ring_nf
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hg_d t).differentiableAt, by simp, ?_⟩
    rw [show deriv g = fun t ↦ Real.exp (t ^ 2) from funext fun t ↦ (hg_d t).deriv]; fun_prop
  have hx_cd : ContDiff ℝ 2 x_lit := by
    rw [hx_eq]; exact contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (Real.contDiff_cosh.comp hg_cd)))
  let x_lit' : ℝ → ℝ := fun t ↦ Real.exp (2 * Real.cosh (g t)) * Real.sinh (g t) * Real.exp (t ^ 2)
  have hx_d (t : ℝ) : HasDerivAt x_lit (x_lit' t) t := by
    rw [hx_eq]
    exact ((((hg_d t).cosh.const_mul 2).exp).const_mul (1 / 2 : ℝ)).congr_deriv
      (by dsimp [x_lit']; ring)
  have hx''_0 : deriv (deriv x_lit) 0 = Real.exp 2 := by
    rw [show deriv x_lit = x_lit' from funext fun t ↦ (hx_d t).deriv]
    let u : ℝ → ℝ := fun t ↦ Real.exp (2 * Real.cosh (g t)) * Real.exp (t ^ 2)
    have hx'_eq : x_lit' = fun t ↦ u t * Real.sinh (g t) := by ext t; dsimp [x_lit', u]; ring
    have hg0 : g 0 = 0 := by simp [g]
    have hu_d0 : DifferentiableAt ℝ u 0 := by
      have hg0_d := (hg_d 0).differentiableAt; dsimp [u]; fun_prop
    have hsinh_0 : HasDerivAt (fun t ↦ Real.sinh (g t)) 1 0 :=
      (hg_d 0).sinh.congr_deriv (by simp [hg0])
    have hprod_d : HasDerivAt (fun t ↦ u t * Real.sinh (g t))
        (deriv u 0 * Real.sinh (g 0) + u 0 * 1) 0 := hu_d0.hasDerivAt.mul hsinh_0
    rw [hx'_eq, hprod_d.deriv]; simp [u, hg0]
  have ha₁₁_an : AnalyticOnNhd ℝ a₁₁ Set.univ := by
    rw [show a₁₁ = fun t ↦ -t by ext t; simp [a₁₁]]; exact analyticOnNhd_id.neg
  refine ⟨by norm_num, ha₁₁_an, (analyticOnNhd_id.pow 2).rexp, hx_cd, by simp [a₁₂], ?_,
    Real.exp_ne_zero 2⟩
  rw [hx''_0]; simp [a₁₂]
end ErratumWitnesses

end Papers.arxiv_2410_08630

end
