module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Zubelli, Kuldeep Singh, Vinicius
   Albani, Ioannis Kourakis, "Travelling wave solutions of an equation of Harry Dym type arising
   in the Black-Scholes framework", arXiv:2412.19020, https://arxiv.org/abs/2412.19020. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import Papers.arxiv_2412_19020.SagdeevPotential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Zero-Curvature Formulation of the Financial Harry Dym Equation

This module formalizes Section 3 (`\label{der1}`–`\label{der8}`) and the PDE `\label{e1}` of
Zubelli, Singh, Albani, and Kourakis, *Travelling wave solutions of an equation of Harry Dym type
arising in the Black-Scholes framework* (`arXiv:2412.19020v2`), together with the travelling-wave
PDE-to-ODE equivalence connecting to `Papers.«arxiv-2412.19020».SagdeevPotential`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2412.19020».IsSpectralODE` and `Papers.«arxiv-2412.19020».fhdMatrixM`: the
  isospectral second-order ODE `ψ_xx - ψ_x = -(λ / v ^ 2) * ψ` and its companion `2×2` matrix
  `M = [[0, 1], [-λ / v ^ 2, 1]]`, with first-order system equivalence
  `isSpectralODE_iff_fhdMatrixM`.
* `Papers.«arxiv-2412.19020».fhdMatrixN`, `isZeroCurvatureAt_fhd_of_fundamentalMatrix`, and
  `isZeroCurvatureAt_fhd_iff_system`: the time-deformation matrix `N = [[A, B], [C, D]]`,
  fundamental-matrix Schwarz compatibility, and exact four-equation zero-curvature system.
* `Papers.«arxiv-2412.19020».fhdTraceFreeMatrixN`, `fhdTraceFreeMatrixN_eq_fhdMatrixN`,
  `isZeroCurvatureAt_fhdTraceFree_iff`, and `fhd_evolution_of_isZeroCurvatureAt`: trace-free AKNS
  reduction and general evolution without pre-assuming `D = -A`.
* `Papers.«arxiv-2412.19020».IsFinancialHarryDymAt`, `IsFinancialHarryDymSol`,
  `IsFinancialHarryDymDivAt`, `IsFinancialHarryDymDivSol`, `fhdSolitonGaugeN`: the Financial
  Harry Dym PDE `v_t = v ^ 3 * (v_xxx - v_x)`, soliton gauge `B = -4 * λ * v`, sharp
  zero-curvature equivalences (`isZeroCurvatureAt_fhdSolitonGaugeN_iff_of_continuousAt`,
  `isZeroCurvatureAt_fhdSolitonGaugeN_iff`), travelling-wave reduction
  (`isFinancialHarryDymSol_travellingWave_iff`, `isFinancialHarryDymDivSol_travellingWave_iff`),
  and concrete positive and negative witnesses.

## Source correspondence

All references below are to `ZSAK2024_v2_arxiv.tex`:

* Section 3 (`der1`, `der2`, lines 151–167): `IsSpectralODE`, `fhdMatrixM`,
  `isSpectralODE_iff_fhdMatrixM`.
* Section 3 (`der3`–`der5d`, lines 168–203): `fhdMatrixN`,
  `isZeroCurvatureAt_fhd_of_fundamentalMatrix`, `isZeroCurvatureAt_fhd_iff_system`.
* Section 3 (`der6a`–`der7`, lines 204–217): `fhdTraceFreeMatrixN`,
  `fhdTraceFreeMatrixN_eq_fhdMatrixN`, `isZeroCurvatureAt_fhdTraceFree_iff`,
  `fhd_evolution_of_isZeroCurvatureAt`.
* Section 3–4 (`der8`, `e1`, lines 219–235): `IsFinancialHarryDymAt`, `IsFinancialHarryDymSol`,
  `IsFinancialHarryDymDivAt`, `IsFinancialHarryDymDivSol`, `fhdSolitonGaugeN`,
  `isZeroCurvatureAt_fhdSolitonGaugeN_iff`, `isFinancialHarryDymSol_travellingWave_iff`,
  `isFinancialHarryDymDivSol_travellingWave_iff`.

The standing nonvanishing hypothesis `v ≠ 0` and non-degeneracy `λ ≠ 0` are made explicit where
division occurs.
-/

@[expose] public section

noncomputable section

open Filter

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2412_19020

/-! ### Spectral Problem and Companion Matrix -/

section SpectralProblem

variable {𝕜' : Type*}

/-- Pointwise second-order spectral ODE `(∂_x^2 - ∂_x) ψ = -(λ / v ^ 2) * ψ` at `(x, t)` with
parameter `lam : 𝕜'` over an `ℝ`-normed field `𝕜'`. -/
def IsSpectralODE [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] (lam : 𝕜') (v : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → 𝕜') (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
    deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x =
      -(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2) * ψ x t

/-- Definitional expansion of `IsSpectralODE`. -/
theorem isSpectralODE_def [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] (lam : 𝕜') (v : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → 𝕜') (x t : ℝ) :
    IsSpectralODE lam v ψ x t =
      (DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
        deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x =
          -(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2) * ψ x t) :=
  rfl

/-- Characterization of `IsSpectralODE`. -/
@[simp, grind =]
theorem isSpectralODE_iff [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] (lam : 𝕜') (v : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → 𝕜') (x t : ℝ) :
    IsSpectralODE lam v ψ x t ↔
      DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
        deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x =
          -(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2) * ψ x t :=
  Iff.rfl

theorem IsSpectralODE.differentiableAt [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {lam : 𝕜'}
    {v : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → 𝕜'} {x t : ℝ} (h : IsSpectralODE lam v ψ x t) :
    DifferentiableAt ℝ (fun y ↦ ψ y t) x :=
  h.1

theorem IsSpectralODE.differentiableAt_deriv [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {lam : 𝕜'}
    {v : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → 𝕜'} {x t : ℝ} (h : IsSpectralODE lam v ψ x t) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x :=
  h.2.1

theorem IsSpectralODE.eq [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {lam : 𝕜'} {v : ℝ → ℝ → ℝ}
    {ψ : ℝ → ℝ → 𝕜'} {x t : ℝ} (h : IsSpectralODE lam v ψ x t) :
    deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x =
      -(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2) * ψ x t :=
  h.2.2

/-- The spatial `2×2` companion matrix `M(x, t) = [[0, 1], [-λ / v(x, t)^2, 1]]` for the
Financial Harry Dym spectral problem. -/
def fhdMatrixM [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) 𝕜' :=
  Matrix.driftedSLMatrix 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2))

/-- Definitional expansion of `fhdMatrixM`. -/
theorem fhdMatrixM_def [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    fhdMatrixM v lam x t = Matrix.driftedSLMatrix 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2)) :=
  rfl

/-- Simp/grind unfolding of `fhdMatrixM`. -/
@[simp, grind =]
theorem fhdMatrixM_apply [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    fhdMatrixM v lam x t = Matrix.driftedSLMatrix 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2)) :=
  rfl

/-- Equivalence between the scalar second-order spectral ODE `IsSpectralODE` and the `2×2`
first-order linear ODE system `Ψ_x = M Ψ` for `Ψ = [ψ, ψ_x]ᵀ`. -/
theorem isSpectralODE_iff_fhdMatrixM [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] (lam : 𝕜')
    (v : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → 𝕜') (x t : ℝ) :
    let Ψ : ℝ → ℝ → Fin 2 → 𝕜' :=
      fun y s i ↦ if i = 0 then ψ y s else deriv (fun z ↦ ψ z s) y
    IsSpectralODE lam v ψ x t ↔
      ∀ i : Fin 2, HasDerivAt (fun y ↦ Ψ y t i) ((fhdMatrixM v lam x t *ᵥ Ψ x t) i) x := by
  intro Ψ
  rw [isSpectralODE_iff, Fin.forall_fin_two]
  have h0 : (fhdMatrixM v lam x t *ᵥ Ψ x t) 0 = deriv (fun z ↦ ψ z t) x := by
    simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (fhdMatrixM v lam x t *ᵥ Ψ x t) 1 =
      -(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2) * ψ x t + deriv (fun z ↦ ψ z t) x := by
    simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hΨ0 : (fun y ↦ Ψ y t 0) = fun y ↦ ψ y t := by
    ext y; simp [Ψ]
  have hΨ1 : (fun y ↦ Ψ y t 1) = fun y ↦ deriv (fun z ↦ ψ z t) y := by
    ext y; simp [Ψ]
  rw [h0, h1, hΨ0, hΨ1]
  constructor
  · rintro ⟨hd1, hd2, heq⟩
    refine ⟨hd1.hasDerivAt, ?_⟩
    exact hd2.hasDerivAt.congr_deriv (sub_eq_iff_eq_add.mp heq)
  · rintro ⟨h1', h2'⟩
    refine ⟨h1'.differentiableAt, h2'.differentiableAt, ?_⟩
    rw [h2'.deriv]
    ring

end SpectralProblem

/-! ### Time Deformation and Zero-Curvature System -/

section ZeroCurvatureSystem

variable {𝕜' : Type*}

/-- Generic `2×2` time-deformation matrix `N(x, t) = [[A(x, t), B(x, t)], [C(x, t), D(x, t)]]`.
-/
def fhdMatrixN (A B C D : ℝ → ℝ → 𝕜') (x t : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜' :=
  Matrix.matrixTwo (A x t) (B x t) (C x t) (D x t)

/-- Definitional expansion of `fhdMatrixN`. -/
theorem fhdMatrixN_def (A B C D : ℝ → ℝ → 𝕜') (x t : ℝ) :
    fhdMatrixN A B C D x t = Matrix.matrixTwo (A x t) (B x t) (C x t) (D x t) :=
  rfl

/-- Simp/grind unfolding of `fhdMatrixN`. -/
@[simp, grind =]
theorem fhdMatrixN_apply (A B C D : ℝ → ℝ → 𝕜') (x t : ℝ) :
    fhdMatrixN A B C D x t = Matrix.matrixTwo (A x t) (B x t) (C x t) (D x t) :=
  rfl

private lemma hasDerivAt_algebraMap_comp [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ algebraMap ℝ 𝕜' (f s)) (algebraMap ℝ 𝕜' f') x := by
  simpa only [Algebra.algebraMap_eq_smul_one] using hf.smul_const (1 : 𝕜')

private lemma hasDerivAt_fhdPotential [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {f : ℝ → ℝ} {f' x : ℝ} (lam : 𝕜') (hf_ne : f x ≠ 0) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (f s)) ^ 2))
      (2 * lam * algebraMap ℝ 𝕜' f' / (algebraMap ℝ 𝕜' (f x)) ^ 3) x := by
  have hreal_sq : HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f x ^ 1 * f') x := hf.pow 2
  have hreal_inv : HasDerivAt (fun s ↦ -(1 / (f s) ^ 2)) (2 * f' / (f x) ^ 3) x := by
    have hinv := (hreal_sq.inv (pow_ne_zero 2 hf_ne)).fun_neg
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [one_div])).congr_deriv ?_
    field_simp [hf_ne]
  have halg : HasDerivAt (fun s ↦ algebraMap ℝ 𝕜' (-(1 / (f s) ^ 2)))
      (algebraMap ℝ 𝕜' (2 * f' / (f x) ^ 3)) x :=
    hasDerivAt_algebraMap_comp hreal_inv
  have hmul := halg.const_mul lam
  have heq : (fun s ↦ lam * algebraMap ℝ 𝕜' (-(1 / (f s) ^ 2))) =
      fun s ↦ -(lam / (algebraMap ℝ 𝕜' (f s)) ^ 2) := by
    ext s
    simp only [map_neg, map_div₀, map_one, map_pow]
    ring
  rw [heq] at hmul
  refine hmul.congr_deriv ?_
  have hne : algebraMap ℝ 𝕜' (f x) ≠ 0 := (map_ne_zero _).mpr hf_ne
  simp only [map_div₀, map_mul, map_ofNat, map_pow]
  field_simp [hne]

/-- Fundamental matrix criterion for the Financial Harry Dym zero-curvature pair
`(fhdMatrixM v lam, fhdMatrixN A B C D)`. -/
theorem isZeroCurvatureAt_fhd_of_fundamentalMatrix [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {A B C D : ℝ → ℝ → 𝕜'} {Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) 𝕜'}
    {x t : ℝ}
    (hΦ : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ 2 (Function.uncurry Φ) (x, t))
    (hdet : (Φ x t).det ≠ 0)
    (hΦ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      Matrix.HasEntryDerivAt (fun y ↦ Φ y p.2)
          (fhdMatrixM v lam p.1 p.2 * Φ p.1 p.2) p.1 ∧
        Matrix.HasEntryDerivAt (fun s ↦ Φ p.1 s)
          (fhdMatrixN A B C D p.1 p.2 * Φ p.1 p.2) p.2)
    (hv_ne : v x t ≠ 0) (hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hA : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hB : DifferentiableAt ℝ (fun y ↦ B y t) x)
    (hC : DifferentiableAt ℝ (fun y ↦ C y t) x)
    (hD : DifferentiableAt ℝ (fun y ↦ D y t) x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdMatrixN A B C D) x t := by
  have hm10 : DifferentiableAt ℝ (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (v x s)) ^ 2)) t :=
    (hasDerivAt_fhdPotential lam hv_ne hv_t.hasDerivAt).differentiableAt
  refine Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero hΦ hdet hΦ_deriv ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hm10]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hA, hB, hC, hD]

/-- Exact four-equation characterization of the zero-curvature condition
`M_t + [M, N] = N_x` for `M = fhdMatrixM v lam` and `N = fhdMatrixN A B C D`. -/
theorem isZeroCurvatureAt_fhd_iff_system [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {A B C D : ℝ → ℝ → 𝕜'} {x t vt : ℝ}
    (hv_ne : v x t ≠ 0) (hvt : HasDerivAt (fun s ↦ v x s) vt t) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdMatrixN A B C D) x t ↔
      (DifferentiableAt ℝ (fun y ↦ A y t) x ∧
        DifferentiableAt ℝ (fun y ↦ B y t) x ∧
        DifferentiableAt ℝ (fun y ↦ C y t) x ∧
        DifferentiableAt ℝ (fun y ↦ D y t) x) ∧
      (C x t + lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2 * B x t = deriv (fun y ↦ A y t) x ∧
        D x t - (A x t + B x t) = deriv (fun y ↦ B y t) x ∧
        2 * lam * algebraMap ℝ 𝕜' vt / (algebraMap ℝ 𝕜' (v x t)) ^ 3 -
          lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2 * (A x t - D x t) + C x t =
          deriv (fun y ↦ C y t) x ∧
        -C x t - lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2 * B x t = deriv (fun y ↦ D y t) x) := by
  have hm10 := hasDerivAt_fhdPotential lam hv_ne hvt
  have hM_eq : (fun y s ↦ fhdMatrixM v lam y s) =
      fun y s ↦ Matrix.matrixTwo 0 1 (-(lam / (algebraMap ℝ 𝕜' (v y s)) ^ 2)) 1 := by
    funext y s
    rw [fhdMatrixM_apply, Matrix.driftedSLMatrix_def]
  have hN_eq : fhdMatrixN A B C D =
      fun y s ↦ Matrix.matrixTwo (A y s) (B y s) (C y s) (D y s) := by
    funext y s
    exact fhdMatrixN_apply A B C D y s
  rw [hM_eq, hN_eq, Matrix.isZeroCurvatureAt_matrixTwo_iff]
  have hm_diff : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : 𝕜')) t ∧
      DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : 𝕜')) t ∧
      DifferentiableAt ℝ (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (v x s)) ^ 2)) t ∧
      DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : 𝕜')) t :=
    ⟨differentiableAt_const _, differentiableAt_const _, hm10.differentiableAt,
      differentiableAt_const _⟩
  simp only [hm_diff, true_and, deriv_const, zero_add, hm10.deriv]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;>
    constructor <;> intro h <;> linear_combination h

end ZeroCurvatureSystem

/-! ### Trace Conservation, Trace-Free Reduction, and General Evolution -/

section TraceFreeAndGeneralEvolution

variable {𝕜' : Type*}

/-- The trace-free AKNS time-deformation matrix associated to `fhdMatrixM v lam` and profile `B`
with spatial derivatives `Bx`, `Bxx`. -/
def fhdTraceFreeMatrixN [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜')
    (B Bx Bxx : ℝ → ℝ → 𝕜') (x t : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜' :=
  Matrix.aknsTraceFree 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2)) (B x t) (Bx x t) (Bxx x t)

/-- Definitional expansion of `fhdTraceFreeMatrixN`. -/
theorem fhdTraceFreeMatrixN_def [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜')
    (B Bx Bxx : ℝ → ℝ → 𝕜') (x t : ℝ) :
    fhdTraceFreeMatrixN v lam B Bx Bxx x t =
      Matrix.aknsTraceFree 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2)) (B x t) (Bx x t)
        (Bxx x t) :=
  rfl

/-- Simp/grind unfolding of `fhdTraceFreeMatrixN`. -/
@[simp, grind =]
theorem fhdTraceFreeMatrixN_apply [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜')
    (B Bx Bxx : ℝ → ℝ → 𝕜') (x t : ℝ) :
    fhdTraceFreeMatrixN v lam B Bx Bxx x t =
      Matrix.aknsTraceFree 1 (-(lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2)) (B x t) (Bx x t)
        (Bxx x t) :=
  rfl

/-- Identification of `fhdTraceFreeMatrixN` with `fhdMatrixN A B C D` for the trace-free ansatz
`A = -(1/2)(Bx + B)`, `D = -A`, `C = -(1/2)(Bxx + Bx) - (λ / v^2) B`. -/
theorem fhdTraceFreeMatrixN_eq_fhdMatrixN [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜')
    (B Bx Bxx : ℝ → ℝ → 𝕜') (x t : ℝ) :
    fhdTraceFreeMatrixN v lam B Bx Bxx x t =
      fhdMatrixN
        (fun y s ↦ -(1 / 2 : 𝕜') * (Bx y s + B y s))
        B
        (fun y s ↦ -(1 / 2 : 𝕜') * (Bxx y s + Bx y s) -
          lam / (algebraMap ℝ 𝕜' (v y s)) ^ 2 * B y s)
        (fun y s ↦ -(-(1 / 2 : 𝕜') * (Bx y s + B y s)))
        x t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Pointwise identification of `fhdTraceFreeMatrixN` with `fhdMatrixN A B C D` under explicit
equations for `A`, `C`, `D`. -/
theorem fhdTraceFreeMatrixN_eq_fhdMatrixN_of_eq [Field 𝕜'] [Algebra ℝ 𝕜'] {v : ℝ → ℝ → ℝ}
    {lam : 𝕜'} {A B C D Bx Bxx : ℝ → ℝ → 𝕜'} {x t : ℝ}
    (hA : A x t = -(1 / 2 : 𝕜') * (Bx x t + B x t))
    (hC : C x t = -(1 / 2 : 𝕜') * (Bxx x t + Bx x t) -
      lam / (algebraMap ℝ 𝕜' (v x t)) ^ 2 * B x t)
    (hD : D x t = -A x t) :
    fhdTraceFreeMatrixN v lam B Bx Bxx x t = fhdMatrixN A B C D x t := by
  rw [fhdTraceFreeMatrixN_eq_fhdMatrixN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA, hC, hD]

/-- Exact evolution equivalence for the trace-free AKNS pair
`(fhdMatrixM v lam, fhdTraceFreeMatrixN v lam B Bx Bxx)` when `lam ≠ 0` and `v x t ≠ 0`. -/
theorem isZeroCurvatureAt_fhdTraceFree_iff [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NeZero (2 : 𝕜')] {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {B Bx Bxx : ℝ → ℝ → 𝕜'}
    {x t vt vx : ℝ} {Bxxx : 𝕜'}
    (hv_ne : v x t ≠ 0) (hlam : lam ≠ 0)
    (hvt : HasDerivAt (fun s ↦ v x s) vt t)
    (hvx : HasDerivAt (fun y ↦ v y t) vx x)
    (hB : HasDerivAt (fun y ↦ B y t) (Bx x t) x)
    (hBx : HasDerivAt (fun y ↦ Bx y t) (Bxx x t) x)
    (hBxx : HasDerivAt (fun y ↦ Bxx y t) Bxxx x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s)
        (fhdTraceFreeMatrixN v lam B Bx Bxx) x t ↔
      algebraMap ℝ 𝕜' vt / (algebraMap ℝ 𝕜' (v x t)) ^ 3 =
        -Bxxx / (4 * lam) + Bx x t / (4 * lam) +
          algebraMap ℝ 𝕜' vx / (algebraMap ℝ 𝕜' (v x t)) ^ 3 * B x t -
          Bx x t / (algebraMap ℝ 𝕜' (v x t)) ^ 2 := by
  have hqt := hasDerivAt_fhdPotential (f := fun s ↦ v x s) lam hv_ne hvt
  have hqx := hasDerivAt_fhdPotential (f := fun y ↦ v y t) lam hv_ne hvx
  have h2 : (2 : 𝕜') ≠ 0 := NeZero.ne 2
  have h4 : (4 : 𝕜') ≠ 0 := (show (4 : 𝕜') = 2 * 2 by norm_num) ▸ mul_ne_zero h2 h2
  have hv_alg : algebraMap ℝ 𝕜' (v x t) ≠ 0 := (map_ne_zero _).mpr hv_ne
  have hM_eq : (fun y s ↦ fhdMatrixM v lam y s) =
      fun y s ↦ Matrix.driftedSLMatrix (1 : 𝕜') (-(lam / (algebraMap ℝ 𝕜' (v y s)) ^ 2)) := by
    funext y s
    exact fhdMatrixM_apply v lam y s
  have hN_eq : fhdTraceFreeMatrixN v lam B Bx Bxx =
      fun y s ↦ Matrix.aknsTraceFree (1 : 𝕜') (-(lam / (algebraMap ℝ 𝕜' (v y s)) ^ 2))
        (B y s) (Bx y s) (Bxx y s) := by
    funext y s
    exact fhdTraceFreeMatrixN_apply v lam B Bx Bxx y s
  rw [hM_eq, hN_eq, Matrix.isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff hqt hqx hB hBx hBxx]
  constructor <;> intro h
  · have hmul : (2 * lam) * (algebraMap ℝ 𝕜' vt / (algebraMap ℝ 𝕜' (v x t)) ^ 3) =
        (2 * lam) * (-Bxxx / (4 * lam) + Bx x t / (4 * lam) +
          algebraMap ℝ 𝕜' vx / (algebraMap ℝ 𝕜' (v x t)) ^ 3 * B x t -
          Bx x t / (algebraMap ℝ 𝕜' (v x t)) ^ 2) := by
      field_simp at h ⊢
      linear_combination h
    exact mul_left_cancel₀ (mul_ne_zero h2 hlam) hmul
  · field_simp at h ⊢
    linear_combination h

/-- General evolution theorem without assuming `D = -A`: if `(fhdMatrixM v lam, fhdMatrixN A B C
D)` satisfies `IsZeroCurvatureAt` on a neighborhood of `x` with `v x t ≠ 0` and `lam ≠ 0`, then
`(A + D)_x = 0`, `B(·, t)` is automatically three times `x`-differentiable at `x`, and `v`
satisfies the general evolution equation. -/
theorem fhd_evolution_of_isZeroCurvatureAt [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NeZero (2 : 𝕜')] {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {A B C D : ℝ → ℝ → 𝕜'} {x t vt vx : ℝ}
    (hzc : ∀ᶠ y in 𝓝 x,
      Matrix.IsZeroCurvatureAt (fun u s ↦ fhdMatrixM v lam u s) (fhdMatrixN A B C D) y t)
    (hv_ne : v x t ≠ 0) (hlam : lam ≠ 0)
    (hvt : HasDerivAt (fun s ↦ v x s) vt t)
    (hvx : HasDerivAt (fun y ↦ v y t) vx x) :
    let Bx := fun y ↦ deriv (fun z ↦ B z t) y
    let Bxx := fun y ↦ deriv Bx y
    HasDerivAt (fun y ↦ A y t + D y t) 0 x ∧
      HasDerivAt (fun y ↦ B y t) (Bx x) x ∧
      HasDerivAt Bx (Bxx x) x ∧
      DifferentiableAt ℝ Bxx x ∧
      algebraMap ℝ 𝕜' vt / (algebraMap ℝ 𝕜' (v x t)) ^ 3 =
        -deriv Bxx x / (4 * lam) + Bx x / (4 * lam) +
          algebraMap ℝ 𝕜' vx / (algebraMap ℝ 𝕜' (v x t)) ^ 3 * B x t -
          Bx x / (algebraMap ℝ 𝕜' (v x t)) ^ 2 := by
  intro Bx Bxx
  have hqt := hasDerivAt_fhdPotential (f := fun s ↦ v x s) lam hv_ne hvt
  have hqx := hasDerivAt_fhdPotential (f := fun y ↦ v y t) lam hv_ne hvx
  have h2 : (2 : 𝕜') ≠ 0 := NeZero.ne 2
  have h4 : (4 : 𝕜') ≠ 0 := (show (4 : 𝕜') = 2 * 2 by norm_num) ▸ mul_ne_zero h2 h2
  have hv_alg : algebraMap ℝ 𝕜' (v x t) ≠ 0 := (map_ne_zero _).mpr hv_ne
  have hM_eq : (fun u s ↦ fhdMatrixM v lam u s) =
      fun u s ↦ Matrix.driftedSLMatrix (1 : 𝕜') (-(lam / (algebraMap ℝ 𝕜' (v u s)) ^ 2)) := by
    funext u s
    exact fhdMatrixM_apply v lam u s
  have hN_eq : fhdMatrixN A B C D =
      fun u s ↦ Matrix.matrixTwo (A u s) (B u s) (C u s) (D u s) := by
    funext u s
    exact fhdMatrixN_apply A B C D u s
  rw [hM_eq, hN_eq] at hzc
  rcases Matrix.akns_evolution_of_isZeroCurvatureAt hzc hqt hqx with
    ⟨hAD, hB, hBx, hBxx, hevol⟩
  refine ⟨hAD, hB, hBx, hBxx, ?_⟩
  have hmul : (2 * lam) * (algebraMap ℝ 𝕜' vt / (algebraMap ℝ 𝕜' (v x t)) ^ 3) =
      (2 * lam) * (-deriv Bxx x / (4 * lam) + Bx x / (4 * lam) +
        algebraMap ℝ 𝕜' vx / (algebraMap ℝ 𝕜' (v x t)) ^ 3 * B x t -
        Bx x / (algebraMap ℝ 𝕜' (v x t)) ^ 2) := by
    field_simp at hevol ⊢
    linear_combination hevol
  exact mul_left_cancel₀ (mul_ne_zero h2 hlam) hmul

end TraceFreeAndGeneralEvolution

/-! ### Financial Harry Dym PDE, Soliton Gauge, and Travelling-Wave Equivalence -/

section FinancialHarryDymPDE

/-- Pointwise classical solution predicate for the Financial Harry Dym PDE
`v_t = v ^ 3 * (v_xxx - v_x)` at `(x, t)`. -/
def IsFinancialHarryDymAt (v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
    deriv (fun s ↦ v x s) t =
      (v x t) ^ 3 *
        (deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
          deriv (fun y ↦ v y t) x)

/-- Definitional expansion of `IsFinancialHarryDymAt`. -/
theorem isFinancialHarryDymAt_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsFinancialHarryDymAt v x t =
      (DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
        deriv (fun s ↦ v x s) t =
          (v x t) ^ 3 *
            (deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
              deriv (fun y ↦ v y t) x)) :=
  rfl

/-- Characterization of `IsFinancialHarryDymAt`. -/
@[simp, grind =]
theorem isFinancialHarryDymAt_iff (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsFinancialHarryDymAt v x t ↔
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
        deriv (fun s ↦ v x s) t =
          (v x t) ^ 3 *
            (deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
              deriv (fun y ↦ v y t) x) :=
  Iff.rfl

theorem IsFinancialHarryDymAt.differentiableAt_time {v : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsFinancialHarryDymAt v x t) : DifferentiableAt ℝ (fun s ↦ v x s) t :=
  h.1

theorem IsFinancialHarryDymAt.contDiffAt_space {v : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsFinancialHarryDymAt v x t) : ContDiffAt ℝ 3 (fun y ↦ v y t) x :=
  h.2.1

theorem IsFinancialHarryDymAt.pde {v : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsFinancialHarryDymAt v x t) :
    deriv (fun s ↦ v x s) t =
      (v x t) ^ 3 *
        (deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
          deriv (fun y ↦ v y t) x) :=
  h.2.2

/-- Global classical solution predicate for the Financial Harry Dym PDE on `ℝ × ℝ`. -/
def IsFinancialHarryDymSol (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, IsFinancialHarryDymAt v x t

/-- Definitional expansion of `IsFinancialHarryDymSol`. -/
theorem isFinancialHarryDymSol_def (v : ℝ → ℝ → ℝ) :
    IsFinancialHarryDymSol v = (∀ x t : ℝ, IsFinancialHarryDymAt v x t) :=
  rfl

/-- Characterization of `IsFinancialHarryDymSol`. -/
@[simp, grind =]
theorem isFinancialHarryDymSol_iff (v : ℝ → ℝ → ℝ) :
    IsFinancialHarryDymSol v ↔ ∀ x t : ℝ, IsFinancialHarryDymAt v x t :=
  Iff.rfl

/-- Pointwise classical solution predicate for the divided Financial Harry Dym PDE
`v_t / v ^ 3 = v_xxx - v_x` with nonvanishing volatility `v x t ≠ 0` at `(x, t)`. -/
def IsFinancialHarryDymDivAt (v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  v x t ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
    deriv (fun s ↦ v x s) t / (v x t) ^ 3 =
      deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
        deriv (fun y ↦ v y t) x

/-- Definitional expansion of `IsFinancialHarryDymDivAt`. -/
theorem isFinancialHarryDymDivAt_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsFinancialHarryDymDivAt v x t =
      (v x t ≠ 0 ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
        deriv (fun s ↦ v x s) t / (v x t) ^ 3 =
          deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
            deriv (fun y ↦ v y t) x) :=
  rfl

/-- Characterization of `IsFinancialHarryDymDivAt`. -/
@[simp, grind =]
theorem isFinancialHarryDymDivAt_iff (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsFinancialHarryDymDivAt v x t ↔
      v x t ≠ 0 ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
        deriv (fun s ↦ v x s) t / (v x t) ^ 3 =
          deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ v w t) z) y) x -
            deriv (fun y ↦ v y t) x :=
  Iff.rfl

/-- Global classical solution predicate for the divided Financial Harry Dym PDE on `ℝ × ℝ`. -/
def IsFinancialHarryDymDivSol (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, IsFinancialHarryDymDivAt v x t

/-- Definitional expansion of `IsFinancialHarryDymDivSol`. -/
theorem isFinancialHarryDymDivSol_def (v : ℝ → ℝ → ℝ) :
    IsFinancialHarryDymDivSol v = (∀ x t : ℝ, IsFinancialHarryDymDivAt v x t) :=
  rfl

/-- Characterization of `IsFinancialHarryDymDivSol`. -/
@[simp, grind =]
theorem isFinancialHarryDymDivSol_iff (v : ℝ → ℝ → ℝ) :
    IsFinancialHarryDymDivSol v ↔ ∀ x t : ℝ, IsFinancialHarryDymDivAt v x t :=
  Iff.rfl

/-- Pointwise equivalence between the divided and polynomial Financial Harry Dym PDEs when
`v x t ≠ 0`. -/
theorem isFinancialHarryDymDivAt_iff_of_ne_zero {v : ℝ → ℝ → ℝ} {x t : ℝ} (hv : v x t ≠ 0) :
    IsFinancialHarryDymDivAt v x t ↔ IsFinancialHarryDymAt v x t := by
  rw [isFinancialHarryDymDivAt_iff, isFinancialHarryDymAt_iff]
  have hv3 : (v x t) ^ 3 ≠ 0 := pow_ne_zero 3 hv
  constructor
  · rintro ⟨_, ht, hx, heq⟩
    refine ⟨ht, hx, ?_⟩
    rw [← heq]
    field_simp [hv3]
  · rintro ⟨ht, hx, heq⟩
    refine ⟨hv, ht, hx, ?_⟩
    rw [heq]
    field_simp [hv3]

/-- Global equivalence between `IsFinancialHarryDymDivSol` and `IsFinancialHarryDymSol` for
everywhere nonvanishing `v`. -/
theorem isFinancialHarryDymDivSol_iff_of_ne_zero {v : ℝ → ℝ → ℝ} (hv : ∀ x t : ℝ, v x t ≠ 0) :
    IsFinancialHarryDymDivSol v ↔ IsFinancialHarryDymSol v := by
  rw [isFinancialHarryDymDivSol_iff, isFinancialHarryDymSol_iff]
  exact forall₂_congr fun x t ↦ isFinancialHarryDymDivAt_iff_of_ne_zero (hv x t)

section SolitonGauge

variable {𝕜' : Type*}

/-- The soliton-gauge specialization `B = -4 * λ * v` of `fhdTraceFreeMatrixN` with spatial
derivatives `Bx = -4 * λ * v_x` and `Bxx = -4 * λ * v_xx`. -/
def fhdSolitonGaugeN [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) 𝕜' :=
  fhdTraceFreeMatrixN v lam
    (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (v y s))
    (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y))
    (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z s) w) y))
    x t

/-- Definitional expansion of `fhdSolitonGaugeN`. -/
theorem fhdSolitonGaugeN_def [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    fhdSolitonGaugeN v lam x t =
      fhdTraceFreeMatrixN v lam
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (v y s))
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y))
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z s) w) y))
        x t :=
  rfl

/-- Simp/grind unfolding of `fhdSolitonGaugeN`. -/
@[simp, grind =]
theorem fhdSolitonGaugeN_apply [Field 𝕜'] [Algebra ℝ 𝕜'] (v : ℝ → ℝ → ℝ) (lam : 𝕜') (x t : ℝ) :
    fhdSolitonGaugeN v lam x t =
      fhdTraceFreeMatrixN v lam
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (v y s))
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y))
        (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z s) w) y))
        x t :=
  rfl

/-- Explicit `2×2` matrix form of `fhdSolitonGaugeN` when `v x t ≠ 0` and `NeZero (2 : 𝕜')`. -/
theorem fhdSolitonGaugeN_eq_matrixTwo [Field 𝕜'] [Algebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    (v : ℝ → ℝ → ℝ) (lam : 𝕜') {x t : ℝ} (hv : v x t ≠ 0) :
    let vx := algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) x)
    let vxx := algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z t) w) x)
    let v0 := algebraMap ℝ 𝕜' (v x t)
    fhdSolitonGaugeN v lam x t =
      Matrix.matrixTwo
        (2 * lam * (vx + v0))
        (-4 * lam * v0)
        (2 * lam * (vxx + vx) + 4 * lam ^ 2 / v0)
        (-2 * lam * (vx + v0)) := by
  intro vx vxx v0
  have h2 : (2 : 𝕜') ≠ 0 := NeZero.ne 2
  have hv0 : v0 ≠ 0 := (map_ne_zero _).mpr hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fhdSolitonGaugeN_apply, vx, vxx, v0] <;> field_simp [h2, hv0] <;> ring

private lemma differentiableAt_algebraMap_iff_of_real [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {h : ℝ → ℝ} {t : ℝ} :
    DifferentiableAt ℝ (fun s ↦ algebraMap ℝ 𝕜' (h s)) t ↔ DifferentiableAt ℝ h t := by
  constructor
  · intro ⟨f', hf'⟩
    have h1_ne : (1 : 𝕜') ≠ 0 := one_ne_zero
    have h1_norm : 0 < ‖(1 : 𝕜')‖ := norm_pos_iff.mpr h1_ne
    have hslope : Tendsto (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t) (𝓝[≠] t) (𝓝 (f' 1)) :=
      hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt
    have hcauchy : Cauchy (Filter.map (slope h t) (𝓝[≠] t)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      have hball : ∀ᶠ x in 𝓝[≠] t,
          dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x) (f' 1) < (ε * ‖(1 : 𝕜')‖) / 2 :=
        Metric.tendsto_nhds.mp hslope ((ε * ‖(1 : 𝕜')‖) / 2)
          (div_pos (mul_pos hε h1_norm) two_pos)
      refine ⟨slope h t '' {x | dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x) (f' 1) <
          (ε * ‖(1 : 𝕜')‖) / 2}, Filter.image_mem_map hball, ?_⟩
      rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
      have hx' : dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x) (f' 1) <
          ε * ‖(1 : 𝕜')‖ / 2 := hx
      have hy' : dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y) (f' 1) <
          ε * ‖(1 : 𝕜')‖ / 2 := hy
      rw [Real.dist_eq]
      have hdiff_norm : ‖slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x -
          slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y‖ =
          |slope h t x - slope h t y| * ‖(1 : 𝕜')‖ := by
        simp only [slope_def_module, Algebra.algebraMap_eq_smul_one, ← sub_smul, smul_smul,
          norm_smul, Real.norm_eq_abs, smul_eq_mul]
      have hdist_lt : ‖slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x -
          slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y‖ < ε * ‖(1 : 𝕜')‖ := by
        calc
          ‖slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x -
              slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y‖
              = dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x)
                  (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y) := (dist_eq_norm _ _).symm
          _ ≤ dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x) (f' 1) +
                dist (f' 1) (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y) := dist_triangle _ _ _
          _ = dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t x) (f' 1) +
                dist (slope (fun s ↦ algebraMap ℝ 𝕜' (h s)) t y) (f' 1) := by
                rw [dist_comm (f' 1)]
          _ < (ε * ‖(1 : 𝕜')‖) / 2 + (ε * ‖(1 : 𝕜')‖) / 2 := add_lt_add hx' hy'
          _ = ε * ‖(1 : 𝕜')‖ := add_halves _
      rw [hdiff_norm, mul_lt_mul_iff_left₀ h1_norm] at hdist_lt
      exact hdist_lt
    obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
    exact (hasDerivAt_iff_tendsto_slope.mpr hL).differentiableAt
  · intro hh
    exact (hasDerivAt_algebraMap_comp hh.hasDerivAt).differentiableAt

private lemma differentiableAt_div_pow_two_inv [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : ℝ → ℝ} {lam : 𝕜'} {t : ℝ}
    (hlam : lam ≠ 0) (hg_cont : ContinuousAt g t) (hg_ne : g t ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (g s)) ^ 2)) t) :
    DifferentiableAt ℝ g t := by
  let q : ℝ → 𝕜' := fun s ↦ -(lam / (algebraMap ℝ 𝕜' (g s)) ^ 2)
  have hq_ne : q t ≠ 0 := by
    simp only [q, neg_ne_zero]
    exact div_ne_zero hlam (pow_ne_zero 2 ((map_ne_zero _).mpr hg_ne))
  have hgsq : DifferentiableAt ℝ (fun s ↦ (algebraMap ℝ 𝕜' (g s)) ^ 2) t := by
    have hev : (fun s ↦ -lam * (q s)⁻¹) =ᶠ[𝓝 t] fun s ↦ (algebraMap ℝ 𝕜' (g s)) ^ 2 := by
      filter_upwards [hg_cont.eventually_ne hg_ne] with s hs
      have hs' : algebraMap ℝ 𝕜' (g s) ≠ 0 := (map_ne_zero _).mpr hs
      simp only [q]
      field_simp [hlam, hs']
    exact ((hdiff.inv hq_ne).const_mul (-lam)).congr_of_eventuallyEq hev.symm
  have hreal_sq : DifferentiableAt ℝ (fun s ↦ (g s) ^ 2) t := by
    have heq : (fun s ↦ (algebraMap ℝ 𝕜' (g s)) ^ 2) =
        fun s ↦ algebraMap ℝ 𝕜' ((g s) ^ 2) := by
      ext s; simp only [map_pow]
    rw [heq] at hgsq
    exact differentiableAt_algebraMap_iff_of_real.mp hgsq
  have hsq_pos : 0 < (g t) ^ 2 := sq_pos_of_ne_zero hg_ne
  have hsqrt : DifferentiableAt ℝ (fun s ↦ Real.sqrt ((g s) ^ 2)) t :=
    hreal_sq.sqrt hsq_pos.ne'
  rcases lt_or_gt_of_ne hg_ne with hneg | hpos
  · have hev : (fun s ↦ -Real.sqrt ((g s) ^ 2)) =ᶠ[𝓝 t] g := by
      filter_upwards [hg_cont.eventually (Iio_mem_nhds hneg)] with s hs
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]
    exact hsqrt.neg.congr_of_eventuallyEq hev.symm
  · have hev : (fun s ↦ Real.sqrt ((g s) ^ 2)) =ᶠ[𝓝 t] g := by
      filter_upwards [hg_cont.eventually (Ioi_mem_nhds hpos)] with s hs
      rw [Real.sqrt_sq hs.le]
    exact hsqrt.congr_of_eventuallyEq hev.symm

/-- Sharp zero-curvature equivalence for the soliton gauge `B = -4 * λ * v` assuming only
`ContinuousAt (fun s ↦ v x s) t` (in time) and `ContDiffAt ℝ 3 (fun y ↦ v y t) x` (in space):
the zero-curvature condition automatically implies `t`-differentiability of `v x ·` and is
equivalent to `IsFinancialHarryDymAt v x t`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_iff_of_continuousAt
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {x t : ℝ}
    (hlam : lam ≠ 0) (hv_ne : v x t ≠ 0)
    (hv_cont : ContinuousAt (fun s ↦ v x s) t)
    (hv_cd : ContDiffAt ℝ 3 (fun y ↦ v y t) x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdSolitonGaugeN v lam) x t ↔
      IsFinancialHarryDymAt v x t := by
  let vx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ v z s) y
  let vxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun w ↦ vx w s) y
  have hv_x_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y :=
    hv_cd.eventually_differentiableAt (by norm_num)
  have hv1_cd : ContDiffAt ℝ 2 (fun y ↦ vx y t) x :=
    hv_cd.derivWithin (m := 2) (by norm_num)
  have hv1_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ vx w t) y :=
    hv1_cd.eventually_differentiableAt (by norm_num)
  have hv2_cd : ContDiffAt ℝ 1 (fun y ↦ vxx y t) x :=
    hv1_cd.derivWithin (m := 1) (by norm_num)
  have hv2_diff : DifferentiableAt ℝ (fun w ↦ vxx w t) x :=
    hv2_cd.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hB : HasDerivAt (fun y ↦ -4 * lam * algebraMap ℝ 𝕜' (v y t))
      (-4 * lam * algebraMap ℝ 𝕜' (vx x t)) x := by
    have hcomp := hasDerivAt_algebraMap_comp (𝕜' := 𝕜') hv_x_ev.self_of_nhds.hasDerivAt
    simpa only [vx] using hcomp.const_mul (-4 * lam)
  have hBx : HasDerivAt (fun y ↦ -4 * lam * algebraMap ℝ 𝕜' (vx y t))
      (-4 * lam * algebraMap ℝ 𝕜' (vxx x t)) x := by
    have hcomp := hasDerivAt_algebraMap_comp (𝕜' := 𝕜') hv1_ev.self_of_nhds.hasDerivAt
    simpa only [vxx] using hcomp.const_mul (-4 * lam)
  have hBxx : HasDerivAt (fun y ↦ -4 * lam * algebraMap ℝ 𝕜' (vxx y t))
      (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun y ↦ vxx y t) x)) x :=
    (hasDerivAt_algebraMap_comp (𝕜' := 𝕜') hv2_diff.hasDerivAt).const_mul (-4 * lam)
  have h4 : (4 : 𝕜') ≠ 0 := (show (4 : 𝕜') = 2 * 2 by norm_num) ▸
    mul_ne_zero (NeZero.ne (2 : 𝕜')) (NeZero.ne (2 : 𝕜'))
  have hv_alg : algebraMap ℝ 𝕜' (v x t) ≠ 0 := (map_ne_zero _).mpr hv_ne
  have hN_eq : fhdSolitonGaugeN v lam = fhdTraceFreeMatrixN v lam
      (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (v y s))
      (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (vx y s))
      (fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (vxx y s)) := by
    funext y s; exact fhdSolitonGaugeN_apply v lam y s
  constructor
  · intro hzc
    have hM0_diff : DifferentiableAt ℝ (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (v x s)) ^ 2)) t := by
      have hdiff := hzc.differentiableAt_time 1 0
      simpa only [fhdMatrixM_apply, Matrix.driftedSLMatrix_one_zero] using hdiff
    have hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t :=
      differentiableAt_div_pow_two_inv hlam hv_cont hv_ne hM0_diff
    rw [hN_eq] at hzc
    have heq := (isZeroCurvatureAt_fhdTraceFree_iff hv_ne hlam hv_t.hasDerivAt
      hv_x_ev.self_of_nhds.hasDerivAt hB hBx hBxx).mp hzc
    have hdiff_alg : algebraMap ℝ 𝕜' (deriv (fun s ↦ v x s) t / (v x t) ^ 3) =
        algebraMap ℝ 𝕜' (deriv (fun y ↦ vxx y t) x - vx x t) := by
      rw [map_div₀, map_pow, map_sub, heq]
      field_simp [hlam, h4, hv_alg]
      ring
    have hpde_div : deriv (fun s ↦ v x s) t / (v x t) ^ 3 =
        deriv (fun y ↦ vxx y t) x - vx x t :=
      (algebraMap ℝ 𝕜').injective hdiff_alg
    refine ⟨hv_t, hv_cd, ?_⟩
    have hv3 : (v x t) ^ 3 ≠ 0 := pow_ne_zero 3 hv_ne
    change deriv (fun s ↦ v x s) t = (v x t) ^ 3 * (deriv (fun y ↦ vxx y t) x - vx x t)
    rw [← hpde_div]
    field_simp [hv3]
  · intro hpde
    have hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t := hpde.differentiableAt_time
    rw [hN_eq, isZeroCurvatureAt_fhdTraceFree_iff hv_ne hlam hv_t.hasDerivAt
      hv_x_ev.self_of_nhds.hasDerivAt hB hBx hBxx]
    have hpde' : deriv (fun s ↦ v x s) t = (v x t) ^ 3 * (deriv (fun y ↦ vxx y t) x - vx x t) :=
      hpde.pde
    have hmap := congrArg (algebraMap ℝ 𝕜') hpde'
    simp only [map_mul, map_pow, map_sub] at hmap
    field_simp [hlam, h4, hv_alg]
    linear_combination hmap

/-- Sharp zero-curvature equivalence for the soliton gauge `B = -4 * λ * v` assuming `lam ≠ 0`,
`v x t ≠ 0`, `DifferentiableAt ℝ (fun s ↦ v x s) t`, and `ContDiffAt ℝ 3 (fun y ↦ v y t) x`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_iff
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {x t : ℝ}
    (hlam : lam ≠ 0) (hv_ne : v x t ≠ 0)
    (hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hv_cd : ContDiffAt ℝ 3 (fun y ↦ v y t) x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdSolitonGaugeN v lam) x t ↔
      IsFinancialHarryDymAt v x t :=
  isZeroCurvatureAt_fhdSolitonGaugeN_iff_of_continuousAt hlam hv_ne hv_t.continuousAt hv_cd

/-- Divided-PDE variant of `isZeroCurvatureAt_fhdSolitonGaugeN_iff_of_continuousAt`: when
`lam ≠ 0`, `v x t ≠ 0`, `ContinuousAt (fun s ↦ v x s) t`, and `ContDiffAt ℝ 3 (fun y ↦ v y t) x`,
zero curvature holds iff `IsFinancialHarryDymDivAt v x t`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_iff_div_of_continuousAt
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {x t : ℝ}
    (hlam : lam ≠ 0) (hv_ne : v x t ≠ 0)
    (hv_cont : ContinuousAt (fun s ↦ v x s) t)
    (hv_cd : ContDiffAt ℝ 3 (fun y ↦ v y t) x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdSolitonGaugeN v lam) x t ↔
      IsFinancialHarryDymDivAt v x t :=
  (isZeroCurvatureAt_fhdSolitonGaugeN_iff_of_continuousAt hlam hv_ne hv_cont hv_cd).trans
    (isFinancialHarryDymDivAt_iff_of_ne_zero hv_ne).symm

/-- Divided-PDE variant of `isZeroCurvatureAt_fhdSolitonGaugeN_iff`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_iff_div
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {x t : ℝ}
    (hlam : lam ≠ 0) (hv_ne : v x t ≠ 0)
    (hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hv_cd : ContDiffAt ℝ 3 (fun y ↦ v y t) x) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM v lam y s) (fhdSolitonGaugeN v lam) x t ↔
      IsFinancialHarryDymDivAt v x t :=
  isZeroCurvatureAt_fhdSolitonGaugeN_iff_div_of_continuousAt hlam hv_ne hv_t.continuousAt hv_cd

/-- Neighborhood version without pre-assuming `t`-differentiability or `v_xxx`: if
`(fhdMatrixM v lam, fhdSolitonGaugeN v lam)` satisfies zero curvature on a spatial neighborhood of
`x` with `v x t ≠ 0`, `ContinuousAt (fun s ↦ v x s) t`, and `DifferentiableAt ℝ (v · t) x`, then
`v_t` and `v_xxx` exist automatically at `(x, t)` and satisfy the Financial Harry Dym PDE. -/
theorem isFinancialHarryDymAt_of_isZeroCurvatureAt_fhdSolitonGaugeN_nhds
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v : ℝ → ℝ → ℝ} {lam : 𝕜'} {x t : ℝ}
    (hzc : ∀ᶠ y in 𝓝 x,
      Matrix.IsZeroCurvatureAt (fun u s ↦ fhdMatrixM v lam u s) (fhdSolitonGaugeN v lam) y t)
    (hlam : lam ≠ 0) (hv_ne : v x t ≠ 0)
    (hv_cont : ContinuousAt (fun s ↦ v x s) t)
    (hv_x : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) x ∧
      deriv (fun s ↦ v x s) t =
        (v x t) ^ 3 *
          (deriv (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) x -
            deriv (fun y ↦ v y t) x) := by
  have hM0_diff : DifferentiableAt ℝ (fun s ↦ -(lam / (algebraMap ℝ 𝕜' (v x s)) ^ 2)) t := by
    have hdiff := hzc.self_of_nhds.differentiableAt_time 1 0
    simpa only [fhdMatrixM_apply, Matrix.driftedSLMatrix_one_zero] using hdiff
  have hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t :=
    differentiableAt_div_pow_two_inv hlam hv_cont hv_ne hM0_diff
  let A : ℝ → ℝ → 𝕜' := fun y s ↦
    -(((-4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y)) +
      1 * (-4 * lam * algebraMap ℝ 𝕜' (v y s))) / 2)
  let B : ℝ → ℝ → 𝕜' := fun y s ↦ -4 * lam * algebraMap ℝ 𝕜' (v y s)
  let C : ℝ → ℝ → 𝕜' := fun y s ↦
    -(((-4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z s) w) y)) +
      1 * (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y))) / 2) +
      (-(lam / (algebraMap ℝ 𝕜' (v y s)) ^ 2)) * (-4 * lam * algebraMap ℝ 𝕜' (v y s))
  let D : ℝ → ℝ → 𝕜' := fun y s ↦
    ((-4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z s) y)) +
      1 * (-4 * lam * algebraMap ℝ 𝕜' (v y s))) / 2
  have hzc_N : ∀ᶠ y in 𝓝 x,
      Matrix.IsZeroCurvatureAt (fun u s ↦ fhdMatrixM v lam u s) (fhdMatrixN A B C D) y t := by
    refine hzc.mono fun y hy ↦ ?_
    convert hy using 2
    funext u s
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, C, D, fhdSolitonGaugeN_apply] <;> ring
  have hevol := fhd_evolution_of_isZeroCurvatureAt hzc_N hv_ne hlam hv_t.hasDerivAt hv_x.hasDerivAt
  rcases hevol with ⟨_, _, _, hBxx_diff, hpde_alg⟩
  have h4 : (4 : 𝕜') ≠ 0 := (show (4 : 𝕜') = 2 * 2 by norm_num) ▸
    mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)
  have h4lam : -4 * lam ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h4) hlam
  have hBx_eq : (fun y ↦ deriv (fun z ↦ B z t) y) =
      fun y ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) y) := by
    funext y
    by_cases hy : DifferentiableAt ℝ (fun z ↦ v z t) y
    · exact ((hasDerivAt_algebraMap_comp hy.hasDerivAt).const_mul (-4 * lam)).deriv
    · have hBy : ¬ DifferentiableAt ℝ (fun z ↦ B z t) y := by
        intro hdiff
        apply hy
        have hdiff' : DifferentiableAt ℝ (fun z ↦ (-4 * lam)⁻¹ * B z t) y :=
          hdiff.const_mul (-4 * lam)⁻¹
        have heq : (fun z ↦ (-4 * lam)⁻¹ * B z t) = fun z ↦ algebraMap ℝ 𝕜' (v z t) := by
          ext z; simp only [B]; rw [inv_mul_cancel_left₀ h4lam]
        rw [heq] at hdiff'
        exact differentiableAt_algebraMap_iff_of_real.mp hdiff'
      rw [deriv_zero_of_not_differentiableAt hy, deriv_zero_of_not_differentiableAt hBy]
      simp
  have hBxx_eq : (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ B z t) w) y) =
      fun y ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) := by
    funext y
    rw [hBx_eq]
    by_cases hy : DifferentiableAt ℝ (fun w ↦ deriv (fun z ↦ v z t) w) y
    · exact ((hasDerivAt_algebraMap_comp hy.hasDerivAt).const_mul (-4 * lam)).deriv
    · have hBy : ¬ DifferentiableAt ℝ
          (fun w ↦ -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) w)) y := by
        intro hdiff
        apply hy
        have hdiff' : DifferentiableAt ℝ
            (fun w ↦ (-4 * lam)⁻¹ * (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) w))) y :=
          hdiff.const_mul (-4 * lam)⁻¹
        have heq : (fun w ↦ (-4 * lam)⁻¹ *
            (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) w))) =
            fun w ↦ algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) w) := by
          ext w; rw [inv_mul_cancel_left₀ h4lam]
        rw [heq] at hdiff'
        exact differentiableAt_algebraMap_iff_of_real.mp hdiff'
      rw [deriv_zero_of_not_differentiableAt hy, deriv_zero_of_not_differentiableAt hBy]
      simp
  have hvxx_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) x := by
    rw [hBxx_eq] at hBxx_diff
    have hdiff' : DifferentiableAt ℝ (fun y ↦ (-4 * lam)⁻¹ *
        (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z t) w) y))) x :=
      hBxx_diff.const_mul (-4 * lam)⁻¹
    have heq : (fun y ↦ (-4 * lam)⁻¹ *
        (-4 * lam * algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z t) w) y))) =
        fun y ↦ algebraMap ℝ 𝕜' (deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) := by
      ext y; rw [inv_mul_cancel_left₀ h4lam]
    rw [heq] at hdiff'
    exact differentiableAt_algebraMap_iff_of_real.mp hdiff'
  refine ⟨hv_t, hvxx_diff, ?_⟩
  have hBxxx_val : deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ B w t) z) y) x =
      -4 * lam * algebraMap ℝ 𝕜' (deriv (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) x) := by
    rw [hBxx_eq]
    exact ((hasDerivAt_algebraMap_comp hvxx_diff.hasDerivAt).const_mul (-4 * lam)).deriv
  have hBx_val : (fun y ↦ deriv (fun z ↦ B z t) y) x =
      -4 * lam * algebraMap ℝ 𝕜' (deriv (fun z ↦ v z t) x) := by
    rw [hBx_eq]
  change (algebraMap ℝ 𝕜' (deriv (fun s ↦ v x s) t) / algebraMap ℝ 𝕜' (v x t) ^ 3) =
      -deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ B w t) z) y) x / (4 * lam) +
        (fun y ↦ deriv (fun z ↦ B z t) y) x / (4 * lam) +
        algebraMap ℝ 𝕜' (deriv (fun y ↦ v y t) x) / algebraMap ℝ 𝕜' (v x t) ^ 3 * B x t -
        (fun y ↦ deriv (fun z ↦ B z t) y) x / algebraMap ℝ 𝕜' (v x t) ^ 2 at hpde_alg
  rw [hBxxx_val, hBx_val] at hpde_alg
  have hv_alg : algebraMap ℝ 𝕜' (v x t) ≠ 0 := (map_ne_zero _).mpr hv_ne
  have hdiff_alg : algebraMap ℝ 𝕜' (deriv (fun s ↦ v x s) t) =
      algebraMap ℝ 𝕜' ((v x t) ^ 3 *
        (deriv (fun y ↦ deriv (fun w ↦ deriv (fun z ↦ v z t) w) y) x -
          deriv (fun y ↦ v y t) x)) := by
    simp only [map_mul, map_pow, map_sub]
    dsimp only [B] at hpde_alg
    field_simp [hlam, h4, hv_alg] at hpde_alg ⊢
    linear_combination hpde_alg
  exact (algebraMap ℝ 𝕜').injective hdiff_alg

end SolitonGauge

/-! ### Travelling-Wave PDE-to-ODE Equivalence -/

section TravellingWaveLink

private lemma deriv_travelling_time {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (Λ x t : ℝ) :
    deriv (fun s ↦ u (x - Λ * s)) t = -Λ * deriv u (x - Λ * t) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hlin : HasDerivAt (fun s ↦ x - Λ * s) (-Λ) t := by
    have hmul : HasDerivAt (fun s ↦ Λ * s) (Λ * 1) t := (hasDerivAt_id t).const_mul Λ
    exact ((hasDerivAt_const t x).sub hmul).congr_deriv (by ring)
  have hcomp := (hu_diff (x - Λ * t)).hasDerivAt.comp t hlin
  exact hcomp.deriv.trans (by ring)

private lemma deriv_travelling_space {u : ℝ → ℝ} (Λ x t : ℝ) :
    deriv (fun y ↦ u (y - Λ * t)) x = deriv u (x - Λ * t) := by
  simpa using deriv_comp_sub_const u (Λ * t) x

private lemma deriv2_travelling_space {u : ℝ → ℝ} (Λ x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ u (z - Λ * t)) y) x =
      deriv (deriv u) (x - Λ * t) := by
  have h1 : (fun y ↦ deriv (fun z ↦ u (z - Λ * t)) y) = fun y ↦ deriv u (y - Λ * t) := by
    funext y; exact deriv_travelling_space Λ y t
  rw [h1]
  simpa using deriv_comp_sub_const (deriv u) (Λ * t) x

private lemma deriv3_travelling_space {u : ℝ → ℝ} (Λ x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u (w - Λ * t)) z) y) x =
      deriv (deriv (deriv u)) (x - Λ * t) := by
  have h2 : (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u (w - Λ * t)) z) y) =
      fun y ↦ deriv (deriv u) (y - Λ * t) := by
    funext y; exact deriv2_travelling_space Λ y t
  rw [h2]
  simpa using deriv_comp_sub_const (deriv (deriv u)) (Λ * t) x

/-- A `C³` profile `u : ℝ → ℝ` generates a global classical travelling-wave solution
`v(x, t) = u(x - Λ * t)` of the Financial Harry Dym PDE if and only if `u` solves the
travelling-wave ODE `IsFhdTravellingWaveODE Λ u` from `SagdeevPotential.lean`. -/
theorem isFinancialHarryDymSol_travellingWave_iff {Λ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    IsFinancialHarryDymSol (fun x t ↦ u (x - Λ * t)) ↔ IsFhdTravellingWaveODE Λ u := by
  rw [isFinancialHarryDymSol_iff, isFhdTravellingWaveODE_iff]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  constructor
  · intro hpde
    refine ⟨hu, fun ξ ↦ ?_⟩
    have hpt := hpde ξ 0
    rw [isFinancialHarryDymAt_iff] at hpt
    rcases hpt with ⟨_, _, heq⟩
    rw [deriv_travelling_time hu1, deriv3_travelling_space, deriv_travelling_space] at heq
    simpa only [mul_zero, sub_zero] using heq
  · rintro ⟨_, hode⟩ x t
    rw [isFinancialHarryDymAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hlin : DifferentiableAt ℝ (fun s ↦ x - Λ * s) t :=
        (differentiableAt_const x).sub ((hasDerivAt_id t).differentiableAt.const_mul Λ)
      exact (hu_diff (x - Λ * t)).comp t hlin
    · exact hu.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
    · rw [deriv_travelling_time hu1, deriv3_travelling_space, deriv_travelling_space]
      exact hode (x - Λ * t)

/-- Divided travelling-wave PDE-to-ODE equivalence for a nonvanishing `C³` profile `u`:
`IsFinancialHarryDymDivSol (fun x t ↦ u (x - Λ * t)) ↔ IsFhdTravellingWaveDivODE Λ u`. -/
theorem isFinancialHarryDymDivSol_travellingWave_iff {Λ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hne : ∀ ξ : ℝ, u ξ ≠ 0) :
    IsFinancialHarryDymDivSol (fun x t ↦ u (x - Λ * t)) ↔ IsFhdTravellingWaveDivODE Λ u := by
  have hv_ne : ∀ x t : ℝ, u (x - Λ * t) ≠ 0 := fun x t ↦ hne (x - Λ * t)
  rw [isFinancialHarryDymDivSol_iff_of_ne_zero hv_ne,
    isFhdTravellingWaveDivODE_iff_of_ne_zero hne]
  exact isFinancialHarryDymSol_travellingWave_iff hu

end TravellingWaveLink

/-! ### Non-Vacuity and Failure Witnesses -/

section Witnesses

/-- Positive constant non-vacuity witness for `IsFinancialHarryDymDivSol`: every nonzero constant
volatility `v(x, t) = v₀` solves both the divided and polynomial Financial Harry Dym PDEs. -/
theorem isFinancialHarryDymDivSol_const {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    IsFinancialHarryDymDivSol (fun _ _ : ℝ ↦ v₀) := by
  intro x t
  rw [isFinancialHarryDymDivAt_iff]
  refine ⟨hv₀, differentiableAt_const v₀, contDiffAt_const, ?_⟩
  simp [deriv_const']

/-- Positive constant non-vacuity witness for the soliton-gauge zero-curvature pair over any
normed field `𝕜'` over `ℝ` with `NeZero (2 : 𝕜')`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_const
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (lam : 𝕜') (hlam : lam ≠ 0) (x t : ℝ) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM (fun _ _ : ℝ ↦ v₀) lam y s)
      (fhdSolitonGaugeN (fun _ _ : ℝ ↦ v₀) lam) x t := by
  exact (isZeroCurvatureAt_fhdSolitonGaugeN_iff hlam hv₀ (differentiableAt_const v₀)
    contDiffAt_const).mpr
    ((isFinancialHarryDymDivAt_iff_of_ne_zero hv₀).mp (isFinancialHarryDymDivSol_const hv₀ x t))

/-- Positive non-constant stationary witness: `v(x, t) = Real.exp x` solves both the divided
Financial Harry Dym PDE and the soliton-gauge zero-curvature equation everywhere on `ℝ × ℝ`. -/
theorem isFinancialHarryDymDivSol_exp :
    IsFinancialHarryDymDivSol (fun x _ : ℝ ↦ Real.exp x) := by
  intro x t
  rw [isFinancialHarryDymDivAt_iff]
  refine ⟨(Real.exp_pos x).ne', differentiableAt_const _, Real.contDiff_exp.contDiffAt, ?_⟩
  have h1 : (fun y ↦ deriv (fun z ↦ Real.exp z) y) = Real.exp := Real.deriv_exp
  simp only [deriv_const', zero_div, h1, sub_self]

/-- Soliton-gauge zero-curvature witness for the non-constant profile `v(x, t) = Real.exp x`. -/
theorem isZeroCurvatureAt_fhdSolitonGaugeN_exp
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {lam : 𝕜'} (hlam : lam ≠ 0) (x t : ℝ) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM (fun u _ ↦ Real.exp u) lam y s)
      (fhdSolitonGaugeN (fun u _ ↦ Real.exp u) lam) x t :=
  (isZeroCurvatureAt_fhdSolitonGaugeN_iff hlam (Real.exp_pos x).ne' (differentiableAt_const _)
    Real.contDiff_exp.contDiffAt).mpr
    ((isFinancialHarryDymDivAt_iff_of_ne_zero (Real.exp_pos x).ne').mp
      (isFinancialHarryDymDivSol_exp x t))

/-- Negative witness: `v(x, t) = t` with `t ≠ 0` fails `IsFinancialHarryDymAt` and hence fails
`Matrix.IsZeroCurvatureAt` in the soliton gauge everywhere on `{t ≠ 0}`. -/
theorem not_isZeroCurvatureAt_fhdSolitonGaugeN_time
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {lam : 𝕜'} (hlam : lam ≠ 0) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ¬ Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM (fun _ r ↦ r) lam y s)
      (fhdSolitonGaugeN (fun _ r ↦ r) lam) x t := by
  rw [isZeroCurvatureAt_fhdSolitonGaugeN_iff hlam ht (hasDerivAt_id t).differentiableAt
    contDiffAt_const, isFinancialHarryDymAt_iff]
  rintro ⟨_, _, hpde⟩
  simp only [deriv_id'', deriv_const', sub_self, mul_zero] at hpde
  exact one_ne_zero hpde

end Witnesses

end FinancialHarryDymPDE

end Papers.arxiv_2412_19020
