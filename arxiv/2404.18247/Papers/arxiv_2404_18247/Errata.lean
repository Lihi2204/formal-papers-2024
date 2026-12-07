module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Papers.arxiv_2404_18247.CosetExamples2D
public import Papers.arxiv_2404_18247.OneScalarLimits
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2404.18247v3`)

Machine-checked counterexamples establishing the four mathematical discrepancies identified in
Cardoso–Mayorga Peña–Nampuri (`arXiv:2404.18247v3`):

1. **Erratum 1** (`fortschr.tex:398,404`, Section `\ref{sec:subsol}`):
   No pair of real `C²` solutions `h₁, h₂` of `h'' = lam * α * h` (`lam * α = ±1`) satisfies
   `h₁² + lam * α * h₂² = 1`, and for the hyperbolic basis `(cosh, sinh)` (`lam * α = 1`,
   `cosh² - sinh² = 1`), the `V = 0` constraint gives `2(a₂² - a₁²)` rather than
   `2(a₁² - a₂²)`.
2. **Erratum 2** (`fortschr.tex:609,652,657`, Section `\ref{sec:modLP}`):
   The `[L, M]` commutator computation omits `τ [A_ρ, Ω] X`; an explicit non-commuting `2×2`
   `SL(2, ℝ)/SO(2)` coset realization `M(ρ) = cosetMatrixSL2 1 ρ` (`det M = 1`, `M.IsSymm`)
   evaluated at `(ρ, v) = (1, 0)` (`ρ > 0`, `rhot₀ > 0`) with `A_ρ = M⁻¹ ∂_ρ M` and
   `Ω = A_ρ - exp(-ρ) • C` satisfies all standing paper assumptions and `∂_ρ (h₀ (Ω - A_ρ)) = 0`
   identically while violating `(609)` and admitting no invertible `C²` eigenmatrix `X`.
3. **Erratum 3** (`fortschr.tex:1902,1905`, Appendix `\ref{sec:A}`):
   On an explicit global Euler–Lagrange trajectory of `L_{Q₀ = 0}` with `h₀ = h₁ = 1`, the
   printed current `J₃` (missing factor `2` in front of the integral) is non-constant, whereas
   the corrected current with factor `2` is conserved.
4. **Erratum 4** (`fortschr.tex:1890`, Appendix `\ref{sec:A}`):
   For `h₀ = 0`, the claim `"J₂ is precisely the current P_C"` has the opposite sign: on an
   explicit global `H = 0` on-shell trajectory for `(Q₀, h₀, h₁) = (0, 0, 1)`, `J₂ = 1` whereas
   the canonical `(A, B, C)` momentum `P_C = -1` (`J₂ = -P_C`).

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`):
  lines `398, 404` (`sec:subsol`), `609-658` (`sec:modLP`), `1890` (`sec:A`), and `1902, 1905`
  (`sec:A`).
-/

public section

namespace Papers.arxiv_2404_18247

open InnerProductSpace Matrix MeasureTheory
open scoped Topology

/-! ### 1. Erratum 1: Subspace Basis Normalization and Sign Error (`fortschr.tex:398,404`) -/

section Erratum1

/-- When `lam * α = 1`, no real `C²` solutions `h₁, h₂` of `h'' = lam * α * h` can satisfy the
printed normalization `h₁² + lam * α * h₂² = 1`. -/
theorem erratum1_basis_impossible_pos {lam α : ℝ} (hla : lam * α = 1)
    {h₁ h₂ h₁' h₂' : ℝ → ℝ}
    (hh₁ : ∀ ρ, HasDerivAt h₁ (h₁' ρ) ρ) (hh₁' : ∀ ρ, HasDerivAt h₁' (lam * α * h₁ ρ) ρ)
    (hh₂ : ∀ ρ, HasDerivAt h₂ (h₂' ρ) ρ) (hh₂' : ∀ ρ, HasDerivAt h₂' (lam * α * h₂ ρ) ρ) :
    ¬ ∀ ρ, h₁ ρ ^ 2 + lam * α * h₂ ρ ^ 2 = 1 := by
  intro hnorm
  have hfirst : ∀ ρ, HasDerivAt (fun r ↦ h₁ r ^ 2 + h₂ r ^ 2)
      (2 * h₁ ρ * h₁' ρ + 2 * h₂ ρ * h₂' ρ) ρ := fun ρ ↦ by
    refine (((hh₁ ρ).pow 2).fun_add ((hh₂ ρ).pow 2)).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  have hconst_deriv : ∀ ρ, 2 * h₁ ρ * h₁' ρ + 2 * h₂ ρ * h₂' ρ = 0 := fun ρ ↦ by
    have hz : HasDerivAt (fun r ↦ h₁ r ^ 2 + h₂ r ^ 2) 0 ρ :=
      (hasDerivAt_const ρ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simpa [hla] using hnorm r)
    exact (hfirst ρ).unique hz
  have hsec : HasDerivAt (fun r ↦ 2 * h₁ r * h₁' r + 2 * h₂ r * h₂' r)
      (2 * (h₁' 0 ^ 2 + h₂' 0 ^ 2 + h₁ 0 ^ 2 + h₂ 0 ^ 2)) 0 := by
    have d1 := ((hh₁ 0).const_mul 2).mul (hh₁' 0)
    have d2 := ((hh₂ 0).const_mul 2).mul (hh₂' 0)
    refine (d1.fun_add d2).congr_deriv ?_
    rw [hla]
    ring
  have hsec0 : HasDerivAt (fun r ↦ 2 * h₁ r * h₁' r + 2 * h₂ r * h₂' r) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hconst_deriv)
  have heq := hsec.unique hsec0
  have hn0 := hnorm 0
  rw [hla, one_mul] at hn0
  nlinarith [sq_nonneg (h₁' 0), sq_nonneg (h₂' 0)]

/-- When `lam * α = -1`, no real `C²` solutions `h₁, h₂` of `h'' = lam * α * h` can satisfy the
printed normalization `h₁² + lam * α * h₂² = 1`. -/
theorem erratum1_basis_impossible_neg {lam α : ℝ} (hla : lam * α = -1)
    {h₁ h₂ h₁' : ℝ → ℝ}
    (hh₁ : ∀ ρ, HasDerivAt h₁ (h₁' ρ) ρ) (hh₁' : ∀ ρ, HasDerivAt h₁' (lam * α * h₁ ρ) ρ) :
    ¬ ∀ ρ, h₁ ρ ^ 2 + lam * α * h₂ ρ ^ 2 = 1 := by
  intro hnorm
  have hcos_coef : ∀ ρ, h₁ ρ * Real.cos ρ - h₁' ρ * Real.sin ρ = h₁ 0 := fun ρ ↦ by
    have hd : ∀ r, HasDerivAt (fun s ↦ h₁ s * Real.cos s - h₁' s * Real.sin s) 0 r := fun r ↦ by
      have d1 := (hh₁ r).mul (Real.hasDerivAt_cos r)
      have d2 := (hh₁' r).mul (Real.hasDerivAt_sin r)
      refine (d1.fun_sub d2).congr_deriv ?_
      rw [hla]
      ring
    have h0 := is_const_of_deriv_eq_zero
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) ρ 0
    simpa using h0
  have hsin_coef : ∀ ρ, h₁ ρ * Real.sin ρ + h₁' ρ * Real.cos ρ = h₁' 0 := fun ρ ↦ by
    have hd : ∀ r, HasDerivAt (fun s ↦ h₁ s * Real.sin s + h₁' s * Real.cos s) 0 r := fun r ↦ by
      have d1 := (hh₁ r).mul (Real.hasDerivAt_sin r)
      have d2 := (hh₁' r).mul (Real.hasDerivAt_cos r)
      refine (d1.fun_add d2).congr_deriv ?_
      rw [hla]
      ring
    have h0 := is_const_of_deriv_eq_zero
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) ρ 0
    simpa using h0
  have hsol : ∀ ρ, h₁ ρ = h₁ 0 * Real.cos ρ + h₁' 0 * Real.sin ρ := fun ρ ↦ by
    have hcs := Real.cos_sq_add_sin_sq ρ
    linear_combination Real.cos ρ * hcos_coef ρ + Real.sin ρ * hsin_coef ρ - h₁ ρ * hcs
  have hzero : ∃ ρ₀, h₁ ρ₀ = 0 := by
    by_cases hp : h₁' 0 = 0
    · refine ⟨Real.pi / 2, ?_⟩
      rw [hsol, hp, Real.cos_pi_div_two, mul_zero, zero_mul, add_zero]
    · refine ⟨Real.arctan (-(h₁ 0) / h₁' 0), ?_⟩
      rw [hsol, Real.cos_arctan, Real.sin_arctan]
      have hpos : 0 < 1 + (-(h₁ 0) / h₁' 0) ^ 2 := by positivity
      have hsq_ne : Real.sqrt (1 + (-(h₁ 0) / h₁' 0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hp, hsq_ne]
      ring
  rcases hzero with ⟨ρ₀, hρ₀⟩
  have hn := hnorm ρ₀
  rw [hla, hρ₀, sq, mul_zero, zero_add] at hn
  nlinarith [sq_nonneg (h₂ ρ₀)]

/-- Standard trigonometric basis `(cos, sin)` for `lam * α = -1` solves `h'' = -h` and satisfies
`cos² + sin² = 1`, violating printed `(398)` at `ρ = π / 2`. -/
theorem erratum1_cos_sin_counterexample :
    (∀ ρ, HasDerivAt (fun r ↦ -Real.sin r) (-Real.cos ρ) ρ) ∧
      (∀ ρ, HasDerivAt (fun r ↦ Real.cos r) (-Real.sin ρ) ρ) ∧
      (∀ ρ, Real.cos ρ ^ 2 + Real.sin ρ ^ 2 = 1) ∧
      Real.cos (Real.pi / 2) ^ 2 + (-1 : ℝ) * Real.sin (Real.pi / 2) ^ 2 ≠ 1 := by
  refine ⟨fun ρ ↦ (Real.hasDerivAt_sin ρ).fun_neg, Real.hasDerivAt_cos,
    Real.cos_sq_add_sin_sq, ?_⟩
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- For `lam = 1, α = 1`, the hyperbolic basis `(cosh, sinh)` satisfies the repaired normalization
`cosh² - sinh² = 1` and `h'' = h`, while `h = a₁ cosh + a₂ sinh` gives
`2 (h')² - 2 h² = 2 (a₂² - a₁²)`, refuting printed `(404)` at `(a₁, a₂) = (1, 0)`. -/
theorem erratum1_cosh_sinh_sign_counterexample :
    (∀ ρ, Real.cosh ρ ^ 2 - (1 : ℝ) * Real.sinh ρ ^ 2 = 1) ∧
      (∀ a₁ a₂ ρ : ℝ,
        2 * (a₁ * Real.sinh ρ + a₂ * Real.cosh ρ) ^ 2 -
            2 * (a₁ * Real.cosh ρ + a₂ * Real.sinh ρ) ^ 2 =
          2 * (a₂ ^ 2 - a₁ ^ 2)) ∧
      (2 * ((1 : ℝ) * Real.sinh 0 + 0 * Real.cosh 0) ^ 2 -
          2 * ((1 : ℝ) * Real.cosh 0 + 0 * Real.sinh 0) ^ 2 ≠
        2 * ((1 : ℝ) ^ 2 - 1 * 0 ^ 2)) := by
  refine ⟨fun ρ ↦ by simp [Real.cosh_sq_sub_sinh_sq], fun a₁ a₂ ρ ↦ ?_, ?_⟩
  · have hcs := Real.cosh_sq_sub_sinh_sq ρ
    linear_combination 2 * (a₂ ^ 2 - a₁ ^ 2) * hcs
  · simp only [Real.sinh_zero, Real.cosh_zero]
    norm_num

end Erratum1

/-! ### 2. Erratum 2: Missing `[A_ρ, Ω]` Commutator (`fortschr.tex:609-658`) -/

section Erratum2

/-- Explicit symmetric `SL(2, ℝ)/SO(2)` coset matrix `M(ρ) = cosetMatrixSL2 1 ρ` (`Δ = 1 > 0`,
`B̃ = ρ`). -/
noncomputable def erratum2M (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := cosetMatrixSL2 1 ρ

/-- Maurer–Cartan current `A_ρ(ρ) = M(ρ)⁻¹ ∂_ρ M(ρ)` associated with `erratum2M`. -/
noncomputable def erratum2A (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (erratum2M ρ)⁻¹ * entrywiseDeriv erratum2M ρ

/-- Explicit traceless diagonal constant matrix `C = [[1, 0], [0, -1]]`. -/
def erratum2C : Matrix (Fin 2) (Fin 2) ℝ := matrixTwo 1 0 0 (-1)

/-- Explicit radial factor `h₀(ρ) = exp ρ` for the `V ≠ 0` counterexample. -/
noncomputable def erratum2h₀ (ρ : ℝ) : ℝ := Real.exp ρ

/-- Explicit `Ω(ρ) = A_ρ(ρ) - exp(-ρ) • C` matching `(657)` with `lam = 1`. -/
noncomputable def erratum2Ω (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  erratum2A ρ - (1 / erratum2h₀ ρ) • erratum2C

/-- Harmonic profile `rhot₀(ρ, v) = exp ρ * cos v` (`∂_ρ² rhot₀ + ∂_v² rhot₀ = 0`). -/
noncomputable def erratum2rhot₀ (ρ v : ℝ) : ℝ := Real.exp ρ * Real.cos v

/-- Dual coordinate `vt₀(ρ, v) = exp ρ * sin v` (`∂_ρ rhot₀ = ∂_v vt₀`, `∂_v rhot₀ = -∂_ρ vt₀`). -/
noncomputable def erratum2vt₀ (ρ v : ℝ) : ℝ := Real.exp ρ * Real.sin v

/-- Explicit spectral parameter `τ(ρ, v)` (`lam = 1`, `sgn = 1`, `ω = 1`). -/
noncomputable def erratum2τ (ρ v : ℝ) : ℝ :=
  bmTauReal 1 1 1 (erratum2rhot₀ ρ v) (erratum2vt₀ ρ v)

/-- `erratum2M` is symmetric, lies in `SL(2, ℝ)/SO(2)` (`det = 1`, `IsUnit`), and yields
`erratum2A ρ = matrixTwo ρ 1 (1 - ρ²) (-ρ)`. -/
theorem erratum2A_eq (ρ : ℝ) :
    (erratum2M ρ).det = 1 ∧ (erratum2M ρ).IsSymm ∧ IsUnit (erratum2M ρ) ∧
      erratum2A ρ = matrixTwo ρ 1 (1 - ρ ^ 2) (-ρ) := by
  have hdet : (erratum2M ρ).det = 1 := cosetMatrixSL2_det one_ne_zero
  have hsymm : (erratum2M ρ).IsSymm := cosetMatrixSL2_isSymm 1 ρ
  have hunit : IsUnit (erratum2M ρ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hderiv : HasEntryDerivAt erratum2M (matrixTwo (2 * ρ) 1 1 0) ρ := by
    have heq : erratum2M = fun r ↦ matrixTwo (1 + r ^ 2) r r 1 := funext fun r ↦ by
      simp [erratum2M, cosetMatrixSL2_def]
    rw [heq, Matrix.hasEntryDerivAt_matrixTwo_iff]
    refine ⟨?_, hasDerivAt_id' ρ, hasDerivAt_id' ρ, hasDerivAt_const ρ 1⟩
    exact ((hasDerivAt_const ρ (1 : ℝ)).add ((hasDerivAt_id' ρ).pow 2)).congr_deriv (by simp)
  have hinv : (erratum2M ρ)⁻¹ = matrixTwo 1 (-ρ) (-ρ) (1 + ρ ^ 2) := by
    simpa [erratum2M] using cosetMatrixSL2_inv (Δ := (1 : ℝ)) (Bt := ρ) one_ne_zero
  refine ⟨hdet, hsymm, hunit, ?_⟩
  rw [erratum2A, hinv, hderiv.entrywiseDeriv_eq, Matrix.matrixTwo_mul]
  congr 1 <;> ring

private lemma erratum2A_hasEntryDerivAt (ρ : ℝ) :
    HasEntryDerivAt erratum2A (matrixTwo 1 0 (-2 * ρ) (-1)) ρ := by
  have heq : erratum2A = fun r ↦ matrixTwo r 1 (1 - r ^ 2) (-r) :=
    funext fun r ↦ (erratum2A_eq r).2.2.2
  rw [heq, Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨hasDerivAt_id' ρ, hasDerivAt_const ρ 1, ?_, (hasDerivAt_id' ρ).neg⟩
  exact ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id' ρ).pow 2)).congr_deriv
    (by simp)

/-- Standing-assumption verification for Erratum #2 at `(ρ, v) = (1, 0)`: `ρ = 1 > 0`,
`rhot₀(1, 0) = exp 1 > 0`, `M(ρ) ∈ SL(2, ℝ)/SO(2)` with `A_ρ = M⁻¹ ∂_ρ M`, and `(rhot₀, vt₀)`
satisfy the Cauchy–Riemann and harmonic equations. -/
theorem erratum2_standing_assumptions :
    (0 : ℝ) < 1 ∧ 0 < erratum2rhot₀ 1 0 ∧ 0 < erratum2h₀ 1 ∧
      (∀ r : ℝ, (erratum2M r).det = 1 ∧ (erratum2M r).IsSymm ∧
        erratum2A r = (erratum2M r)⁻¹ * entrywiseDeriv erratum2M r) ∧
      (∀ x y : ℝ, partialRho erratum2rhot₀ x y = partialV erratum2vt₀ x y ∧
        partialV erratum2rhot₀ x y = -(1 : ℝ) * partialRho erratum2vt₀ x y) ∧
      (1 * partialRho (partialRho erratum2rhot₀) 1 0 +
        partialV (partialV erratum2rhot₀) 1 0 = 0) := by
  have hcr : ∀ x y : ℝ, partialRho erratum2rhot₀ x y = partialV erratum2vt₀ x y ∧
      partialV erratum2rhot₀ x y = -(1 : ℝ) * partialRho erratum2vt₀ x y := fun x y ↦ by
    have h1 : HasDerivAt (fun r ↦ erratum2rhot₀ r y) (Real.exp x * Real.cos y) x :=
      (Real.hasDerivAt_exp x).mul_const (Real.cos y)
    have h2 : HasDerivAt (fun s ↦ erratum2rhot₀ x s) (Real.exp x * (-Real.sin y)) y :=
      (Real.hasDerivAt_cos y).const_mul (Real.exp x)
    have h3 : HasDerivAt (fun r ↦ erratum2vt₀ r y) (Real.exp x * Real.sin y) x :=
      (Real.hasDerivAt_exp x).mul_const (Real.sin y)
    have h4 : HasDerivAt (fun s ↦ erratum2vt₀ x s) (Real.exp x * Real.cos y) y :=
      (Real.hasDerivAt_sin y).const_mul (Real.exp x)
    rw [partialRho_def, partialV_def, partialRho_def, partialV_def,
      h1.deriv, h2.deriv, h3.deriv, h4.deriv]
    exact ⟨rfl, by ring⟩
  have hr_cd : ContDiff ℝ 2 (Function.uncurry erratum2rhot₀) :=
    contDiff_fst.exp.mul contDiff_snd.cos
  have hv_cd : ContDiff ℝ 2 (Function.uncurry erratum2vt₀) :=
    contDiff_fst.exp.mul contDiff_snd.sin
  have hharm := harmonic_of_cauchyRiemann2D (lam := (1 : ℝ)) (one_pow 2)
    (hr := hr_cd.contDiffAt (x := (1, 0))) (hv := hv_cd.contDiffAt (x := (1, 0)))
    (Filter.Eventually.of_forall fun p ↦ hcr p.1 p.2)
  refine ⟨one_pos, ?_, Real.exp_pos 1, fun r ↦ ?_, hcr, hharm.1⟩
  · simp [erratum2rhot₀, Real.exp_pos]
  · obtain ⟨hd, hs, _, _⟩ := erratum2A_eq r
    exact ⟨hd, hs, rfl⟩

/-- The paper's compatibility equation `∂_ρ (h₀ (Ω - A_ρ)) = 0` holds everywhere for
`(erratum2A, erratum2Ω, erratum2h₀)`. -/
theorem erratum2_deriv_zero (ρ : ℝ) :
    HasEntryDerivAt (fun r ↦ erratum2h₀ r • (erratum2Ω r - (1 : ℝ) • erratum2A r)) 0 ρ := by
  have hconst : ∀ r, erratum2h₀ r • (erratum2Ω r - (1 : ℝ) • erratum2A r) = -erratum2C := fun r ↦ by
    dsimp only [erratum2Ω, erratum2h₀]
    rw [one_smul, sub_sub_cancel_left, smul_neg, smul_smul, one_div,
      mul_inv_cancel₀ (Real.exp_ne_zero r), one_smul]
  rw [hasEntryDerivAt_iff]
  intro i j
  refine (hasDerivAt_const ρ (-erratum2C i j)).congr_of_eventuallyEq ?_
  filter_upwards with r
  simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) (hconst r)

/-- At `ρ = 1 > 0`, `adCommutator (erratum2A 1) (erratum2Ω 1) = [[0, 2 exp(-1)], [0, 0]] ≠ 0`. -/
theorem erratum2_commutator_ne_zero :
    adCommutator (erratum2A 1) (erratum2Ω 1) = matrixTwo 0 (2 * Real.exp (-1)) 0 0 ∧
      adCommutator (erratum2A 1) (erratum2Ω 1) ≠ 0 := by
  have hA1 : erratum2A 1 = matrixTwo 1 1 0 (-1) := by
    have h := (erratum2A_eq 1).2.2.2
    norm_num at h
    exact h
  have hval : adCommutator (erratum2A 1) (erratum2Ω 1) = matrixTwo 0 (2 * Real.exp (-1)) 0 0 := by
    dsimp only [erratum2Ω, erratum2h₀, erratum2C]
    rw [hA1, one_div, ← Real.exp_neg, Matrix.matrixTwo_smul, Matrix.matrixTwo_sub,
      Matrix.adCommutator_matrixTwo]
    congr 1 <;> ring
  refine ⟨hval, ?_⟩
  intro hz
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hval.symm.trans hz)
  simp only [matrixTwo_zero_one, Matrix.zero_apply] at h01
  exact mul_ne_zero two_ne_zero (Real.exp_ne_zero (-1)) h01

private lemma hasFDerivAt_erratum2τ_coord :
    HasFDerivAt (Function.uncurry (bmTauReal 1 1 1))
      (fderiv ℝ (Function.uncurry (bmTauReal 1 1 1)) (Real.exp 1, (0 : ℝ)))
      (Real.exp 1, (0 : ℝ)) := by
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (Real.exp 1, (0 : ℝ)) :=
    differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (Real.exp 1, (0 : ℝ)) :=
    differentiableAt_snd
  have hsub : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 1 - p.2) (Real.exp 1, (0 : ℝ)) :=
    (differentiableAt_const (1 : ℝ)).fun_sub hsnd
  have hpos_rad : 0 < (1 - (0 : ℝ)) ^ 2 + 1 * (Real.exp 1) ^ 2 := by positivity
  have hrad : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ Real.sqrt ((1 - p.2) ^ 2 + 1 * p.1 ^ 2)) (Real.exp 1, (0 : ℝ)) :=
    ((hsub.fun_pow 2).fun_add ((hfst.fun_pow 2).const_mul (1 : ℝ))).sqrt hpos_rad.ne'
  have hnum : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ -1 * (1 - p.2) + 1 * Real.sqrt ((1 - p.2) ^ 2 + 1 * p.1 ^ 2))
      (Real.exp 1, (0 : ℝ)) :=
    (hsub.const_mul (-1 : ℝ)).fun_add (hrad.const_mul (1 : ℝ))
  have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1)⁻¹) (Real.exp 1, (0 : ℝ)) :=
    hfst.inv (Real.exp_ne_zero 1)
  have hdiv := hnum.mul hinv
  have htot : DifferentiableAt ℝ (Function.uncurry (bmTauReal 1 1 1)) (Real.exp 1, (0 : ℝ)) :=
    hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦ by
      simp only [Pi.mul_apply]
      change bmTauReal 1 1 1 p.1 p.2 =
        (-1 * (1 - p.2) + 1 * Real.sqrt ((1 - p.2) ^ 2 + 1 * p.1 ^ 2)) * (p.1)⁻¹
      rw [bmTauReal_def, div_eq_mul_inv])
  exact htot.hasFDerivAt

private lemma erratum2_tau_deriv_relations :
    ∃ τ_ρ τ_v : ℝ,
      HasDerivAt (fun r ↦ erratum2τ r 0) τ_ρ 1 ∧
      HasDerivAt (fun s ↦ erratum2τ 1 s) τ_v 0 ∧
      (-τ_v + erratum2τ 1 0 * τ_ρ =
        -(erratum2τ 1 0) ^ 2 * (Real.exp 1 / Real.exp 1) - erratum2τ 1 0 * 0) ∧
      (1 * τ_ρ + erratum2τ 1 0 * τ_v =
        1 * erratum2τ 1 0 * (Real.exp 1 / Real.exp 1) - (erratum2τ 1 0) ^ 2 * 0) := by
  have hτ_pos : 0 < (1 - erratum2vt₀ 1 0) ^ 2 + 1 * (erratum2rhot₀ 1 0) ^ 2 := by
    simp only [erratum2rhot₀, erratum2vt₀, Real.sin_zero, Real.cos_zero]; positivity
  have hρ_ne : erratum2rhot₀ 1 0 ≠ 0 := by simp [erratum2rhot₀, Real.exp_ne_zero]
  have hcur : bmSpectralCurve 1 (erratum2rhot₀ 1 0) (erratum2vt₀ 1 0) 1 (erratum2τ 1 0) :=
    bmTauReal_mem_bmSpectralCurve (by norm_num) (by norm_num) hρ_ne (le_of_lt hτ_pos)
  have hden : (1 : ℝ) + (erratum2τ 1 0) ^ 2 ≠ 0 :=
    bmSpectralCurve_add_sq_ne_zero hcur (by norm_num) (ne_of_gt hτ_pos)
  have hrhot_r : HasDerivAt (fun r ↦ erratum2rhot₀ r 0) (Real.exp 1) 1 := by
    simpa [erratum2rhot₀] using Real.hasDerivAt_exp 1
  have hrhot_v : HasDerivAt (fun s ↦ erratum2rhot₀ 1 s) 0 0 := by
    simpa [erratum2rhot₀] using (Real.hasDerivAt_cos 0).const_mul (Real.exp 1)
  have hvt_r : HasDerivAt (fun r ↦ erratum2vt₀ r 0) 0 1 := by
    simpa [erratum2vt₀] using (hasDerivAt_const (1 : ℝ) (0 : ℝ))
  have hvt_v : HasDerivAt (fun s ↦ erratum2vt₀ 1 s) (Real.exp 1) 0 := by
    simpa [erratum2vt₀] using (Real.hasDerivAt_sin 0).const_mul (Real.exp 1)
  have hcurve_nb : ∀ᶠ p : ℝ × ℝ in 𝓝 (erratum2rhot₀ 1 0, erratum2vt₀ 1 0),
      bmSpectralCurve 1 p.1 p.2 1 (bmTauReal 1 1 1 p.1 p.2) := by
    have hcont1 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2 + 1 * p.1 ^ 2) :=
      ((continuous_const.sub continuous_snd).pow 2).add
        (continuous_const.mul (continuous_fst.pow 2))
    have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (erratum2rhot₀ 1 0, erratum2vt₀ 1 0),
        0 < (1 - p.2) ^ 2 + 1 * p.1 ^ 2 :=
      hcont1.continuousAt.eventually (lt_mem_nhds hτ_pos)
    have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (erratum2rhot₀ 1 0, erratum2vt₀ 1 0), p.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hρ_ne)
    filter_upwards [hpos, hne] with p hp hpn
    exact bmTauReal_mem_bmSpectralCurve (by norm_num) (by norm_num) hpn (le_of_lt hp)
  have hFτ : HasFDerivAt (Function.uncurry (bmTauReal 1 1 1))
      (fderiv ℝ (Function.uncurry (bmTauReal 1 1 1)) (Real.exp 1, 0))
      (erratum2rhot₀ 1 0, erratum2vt₀ 1 0) := by
    simpa [erratum2rhot₀, erratum2vt₀] using hasFDerivAt_erratum2τ_coord
  obtain ⟨h1, h2, _, h4, h5⟩ := bmTau_chain_hasDerivAt hFτ hcurve_nb hrhot_r hrhot_v hvt_r hvt_v
    rfl (by simp) (by norm_num) hρ_ne hden
  refine ⟨_, _, h1, h2, ?_, ?_⟩
  · simpa [erratum2τ, erratum2rhot₀, erratum2vt₀] using h4
  · simpa [erratum2τ, erratum2rhot₀, erratum2vt₀] using h5

private lemma erratum2_tau_ne_zero : erratum2τ 1 0 ≠ 0 := by
  have hτ_pos : 0 < (1 - erratum2vt₀ 1 0) ^ 2 + 1 * (erratum2rhot₀ 1 0) ^ 2 := by
    simp only [erratum2rhot₀, erratum2vt₀, Real.sin_zero, Real.cos_zero]; positivity
  have hρ_ne : erratum2rhot₀ 1 0 ≠ 0 := by simp [erratum2rhot₀, Real.exp_ne_zero]
  have hcur : bmSpectralCurve 1 (erratum2rhot₀ 1 0) (erratum2vt₀ 1 0) 1 (erratum2τ 1 0) :=
    bmTauReal_mem_bmSpectralCurve (by norm_num) (by norm_num) hρ_ne (le_of_lt hτ_pos)
  exact bmSpectralCurve_ne_zero hcur one_ne_zero hρ_ne

private lemma hasEntryDerivAt_erratum2Ω :
    HasEntryDerivAt erratum2Ω
      (matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1))) 1 := by
  have hinv : HasDerivAt (fun r ↦ 1 / erratum2h₀ r) (-Real.exp (-1)) 1 := by
    have hd : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-1)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).neg.exp)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    simp [erratum2h₀, Real.exp_neg, one_div]
  have heq : erratum2Ω = fun s ↦ matrixTwo s 1 (1 - s ^ 2) (-s) -
      (1 / erratum2h₀ s) • matrixTwo 1 0 0 (-1) := funext fun s ↦ by
    dsimp only [erratum2Ω, erratum2C]
    rw [(erratum2A_eq s).2.2.2]
  rw [hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun s ↦ erratum2Ω s 0 0)
      (matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1)) 0 0) 1
    rw [matrixTwo_zero_zero]
    refine (((hasDerivAt_id' (1 : ℝ)).sub hinv).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [heq]; simp
  · change HasDerivAt (fun s ↦ erratum2Ω s 0 1)
      (matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1)) 0 1) 1
    rw [matrixTwo_zero_one]
    refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [heq]; simp
  · change HasDerivAt (fun s ↦ erratum2Ω s 1 0)
      (matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1)) 1 0) 1
    rw [matrixTwo_one_zero]
    refine (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' (1 : ℝ)).pow 2)).congr_deriv
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [heq]; simp
  · change HasDerivAt (fun s ↦ erratum2Ω s 1 1)
      (matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1)) 1 1) 1
    rw [matrixTwo_one_one]
    refine (((hasDerivAt_id' (1 : ℝ)).neg.add hinv).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [heq]; simp

/-- Explicit off-shell counterexample to printed `(609)` and `(652)` on `SL(2, ℝ)/SO(2)` coset
data at `(ρ, v) = (1, 0)`: for `X(ρ, v) = 1`, the difference between `[L, M_mod] X` and the
printed RHS of `(609)` (which omits `τ [A_ρ, Ω] X`) is
`erratum2τ 1 0 • [[0, 2 exp(-1)], [0, 0]] ≠ 0`. -/
theorem erratum2_printed_609_false :
    let X : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
    let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
    let L_f := fun r s ↦ bmOpL (erratum2τ r s) (erratum2A r) (X r s) (X_ρ r s) (X_v r s)
    let M_f := fun r s ↦
      modBmOpM 1 (erratum2τ r s) (erratum2Ω r) (X r s) (X_ρ r s) (X_v r s)
    let A_ρ' : Matrix (Fin 2) (Fin 2) ℝ := matrixTwo 1 0 (-2) (-1)
    let Ω' : Matrix (Fin 2) (Fin 2) ℝ := matrixTwo (1 + Real.exp (-1)) 0 (-2) (-1 - Real.exp (-1))
    let τ_ρ := deriv (fun r ↦ erratum2τ r 0) 1
    let τ_v := deriv (fun s ↦ erratum2τ 1 s) 0
    let printed609 :=
      erratum2τ 1 0 • (Ω' - (1 : ℝ) • A_ρ') * X 1 0 +
        (-τ_v + erratum2τ 1 0 * τ_ρ) • X_v 1 0 -
        ((1 : ℝ) * τ_ρ + erratum2τ 1 0 * τ_v) • (X_ρ 1 0 + erratum2A 1 * X 1 0)
    (-entrywiseDeriv (fun s ↦ M_f 1 s) 0 +
        erratum2τ 1 0 • (entrywiseDeriv (fun r ↦ M_f r 0) 1 + erratum2A 1 * M_f 1 0)) -
      ((1 : ℝ) • entrywiseDeriv (fun r ↦ L_f r 0) 1 +
        erratum2τ 1 0 • entrywiseDeriv (fun s ↦ L_f 1 s) 0 + erratum2Ω 1 * L_f 1 0) ≠
      printed609 := by
  intro X X_ρ X_v L_f M_f A_ρ' Ω' τ_ρ τ_v printed609
  obtain ⟨τ_ρ0, τ_v0, hτr, hτv, _, _⟩ := erratum2_tau_deriv_relations
  have hτr' : HasDerivAt (fun r ↦ erratum2τ r 0) τ_ρ 1 := by simpa [τ_ρ, hτr.deriv] using hτr
  have hτv' : HasDerivAt (fun s ↦ erratum2τ 1 s) τ_v 0 := by simpa [τ_v, hτv.deriv] using hτv
  have hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (1, 0) := fun _ _ ↦
    contDiffAt_const
  have hA : HasEntryDerivAt erratum2A A_ρ' 1 := by
    simpa [A_ρ'] using erratum2A_hasEntryDerivAt 1
  have hcomm := modBmLaxCommutator_offShell (lam := (1 : ℝ)) hX hτr' hτv' hA
    hasEntryDerivAt_erratum2Ω
  dsimp only at hcomm
  intro heq
  rw [hcomm] at heq
  have hres : erratum2τ 1 0 • adCommutator (erratum2A 1) (erratum2Ω 1) * X 1 0 = 0 := by
    have hadd :
        erratum2τ 1 0 • (Ω' - (1 : ℝ) • A_ρ' + adCommutator (erratum2A 1) (erratum2Ω 1)) *
            X 1 0 +
          (-τ_v + erratum2τ 1 0 * τ_ρ) • X_v 1 0 -
          ((1 : ℝ) * τ_ρ + erratum2τ 1 0 * τ_v) • (X_ρ 1 0 + erratum2A 1 * X 1 0) -
          printed609 = 0 := sub_eq_zero.mpr heq
    have hsimp :
        erratum2τ 1 0 • (Ω' - (1 : ℝ) • A_ρ' + adCommutator (erratum2A 1) (erratum2Ω 1)) *
            X 1 0 +
          (-τ_v + erratum2τ 1 0 * τ_ρ) • X_v 1 0 -
          ((1 : ℝ) * τ_ρ + erratum2τ 1 0 * τ_v) • (X_ρ 1 0 + erratum2A 1 * X 1 0) -
          printed609 =
        erratum2τ 1 0 • adCommutator (erratum2A 1) (erratum2Ω 1) * X 1 0 := by
      dsimp only [printed609]
      simp only [smul_add, add_mul]
      abel
    rwa [hsimp] at hadd
  have hX1 : X 1 0 = 1 := rfl
  rw [hX1, mul_one, smul_eq_zero] at hres
  exact erratum2_commutator_ne_zero.2 (hres.resolve_left erratum2_tau_ne_zero)

/-- Nonexistence of any local invertible `C²` solution `X` of `(bmOpL = 0, modBmOpM = 0)` near
`(ρ, v) = (1, 0)` for the `SL(2, ℝ)/SO(2)` coset data
`(erratum2M, erratum2A, erratum2Ω, erratum2h₀)` satisfying `(657)`. -/
theorem erratum2_no_invertible_solution (X : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (1, 0))
    (hunit : IsUnit (X 1 0)) :
    ¬ (let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
       let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
       ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 0),
         bmOpL (erratum2τ p.1 p.2) (erratum2A p.1) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) = 0 ∧
         modBmOpM 1 (erratum2τ p.1 p.2) (erratum2Ω p.1) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) =
           0) := by
  intro hsol
  obtain ⟨τ_ρ0, τ_v0, hτr, hτv, hrel1, hrel2⟩ := erratum2_tau_deriv_relations
  have hA : HasEntryDerivAt erratum2A (matrixTwo 1 0 (-2) (-1)) 1 := by
    simpa using erratum2A_hasEntryDerivAt 1
  have hh₀_deriv : HasDerivAt erratum2h₀ (Real.exp 1) 1 := by
    change HasDerivAt Real.exp (Real.exp 1) 1
    exact Real.hasDerivAt_exp 1
  have hh₀_ne : erratum2h₀ 1 ≠ 0 := Real.exp_ne_zero 1
  have hcompat := modBmLax_compatibility_exact (lam := (1 : ℝ)) (rhot₀_v_div := (0 : ℝ))
    hX hτr hτv hA hasEntryDerivAt_erratum2Ω hh₀_deriv hh₀_ne
    (by simpa [erratum2h₀] using hrel1) (by simpa [erratum2h₀] using hrel2) hsol
  have hiff := modBmLax_deriv_zero_iff_commute hcompat erratum2_tau_ne_zero hunit hh₀_ne
  exact erratum2_commutator_ne_zero.2 (hiff.mp (erratum2_deriv_zero 1).entrywiseDeriv_eq)

end Erratum2

/-! ### 3. Erratum 3: Missing Factor `2` in `Q₀ = 0` Conserved Current (`fortschr.tex:1902,1905`) -/

section Erratum3

/-- Explicit global trajectory `(Â(R), B̂(R), φ(R)) = (0, log(3 R), 0)` on `R > 0`. -/
noncomputable def erratum3Q (R : ℝ) : Config3 :=
  mkConfig3 0 (Real.log (3 * R)) 0

/-- Velocity `(0, R⁻¹, 0)` of `erratum3Q`. -/
noncomputable def erratum3V (R : ℝ) : Config3 :=
  mkConfig3 0 R⁻¹ 0

/-- Phase-space trajectory `(q(R), P(R))` corresponding to `erratum3Q` under
`oneScalarQ0ZeroMomentum`. -/
noncomputable def erratum3Gamma (R : ℝ) : Config3 × Config3 :=
  (erratum3Q R, oneScalarQ0ZeroMomentum (erratum3V R))

private lemma cfg3_ext {a b : Config3} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) :
    a = b := by
  ext i
  fin_cases i <;> assumption

private noncomputable def coordProj (i : Fin 3) : Config3 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem coordProj_apply (i : Fin 3) (v : Config3) : coordProj i v = v i := by rfl

private theorem hfd_coord (i : Fin 3) (x : Config3) :
    HasFDerivAt (fun v : Config3 ↦ v i) (coordProj i) x := (coordProj i).hasFDerivAt

private theorem hfd_fst (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 i)
      ((coordProj i).comp (.fst ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.fst ℝ Config3 Config3)).hasFDerivAt

private theorem hfd_snd (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 i)
      ((coordProj i).comp (.snd ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.snd ℝ Config3 Config3)).hasFDerivAt

private noncomputable def basis3 : Fin 3 → Config3
  | 0 => mkConfig3 1 0 0
  | 1 => mkConfig3 0 1 0
  | 2 => mkConfig3 0 0 1

private lemma hasDerivAt_mkConfig3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ r : ℝ}
    (h₀ : HasDerivAt f₀ d₀ r) (h₁ : HasDerivAt f₁ d₁ r) (h₂ : HasDerivAt f₂ d₂ r) :
    HasDerivAt (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) (mkConfig3 d₀ d₁ d₂) r := by
  rw [show (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) = fun s ↦
        f₀ s • basis3 0 + f₁ s • basis3 1 + f₂ s • basis3 2
      from funext fun _ ↦ cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3]),
    show mkConfig3 d₀ d₁ d₂ = d₀ • basis3 0 + d₁ • basis3 1 + d₂ • basis3 2
      from cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3])]
  exact ((h₀.smul_const _).fun_add (h₁.smul_const _)).fun_add (h₂.smul_const _)

private noncomputable def erratum3ForceVec (R : ℝ) : Config3 :=
  mkConfig3 0 (2 / (3 * R ^ 2)) 0

private lemma hasDerivAt_erratum3Q {R : ℝ} (hR : 0 < R) :
    HasDerivAt erratum3Q (erratum3V R) R := by
  have hlog : HasDerivAt (fun s ↦ Real.log (3 * s)) R⁻¹ R := by
    have hd := ((hasDerivAt_id' R).const_mul (3 : ℝ)).log (mul_ne_zero (by norm_num) hR.ne')
    refine hd.congr_deriv ?_
    field_simp [hR.ne']
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 R := hasDerivAt_const R 0
  exact hasDerivAt_mkConfig3 h0 hlog h0

private lemma hasFDerivAt_erratumQ0_snd (h₀ h₁ : ℝ) (q v : Config3) :
    HasFDerivAt (fun u ↦ oneScalarQ0ZeroLagrangian h₀ h₁ (q, u))
      (innerSL ℝ (oneScalarQ0ZeroMomentum v)) v := by
  have d0 := ((hfd_coord 0 v).pow 2).const_mul (1 / 3 : ℝ)
  have d1 := ((hfd_coord 1 v).pow 2).const_mul (1 / 3 : ℝ)
  have d2 := (hfd_coord 2 v).pow 2
  have dc := hasFDerivAt_const (𝕜 := ℝ) (Real.exp (-2 * q 1) *
    (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (q 2) + h₁ * Real.exp (-q 2)) ^ 2)) v
  have hd := ((d0.fun_sub d1).fun_add d2).fun_sub dc
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · rw [oneScalarQ0ZeroLagrangian_def]
  · ext w
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, oneScalarQ0ZeroMomentum_def]
    simp only [smul_apply, add_apply, sub_apply, zero_apply, coordProj_apply,
      mkConfig3_zero, mkConfig3_one, mkConfig3_two, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Nat.reduceSub, pow_one, star_trivial]
    ring

private lemma hasFDerivAt_erratumQ0_fst {R : ℝ} (hR : 0 < R) :
    HasFDerivAt (fun y ↦ oneScalarQ0ZeroLagrangian 1 1 (y, erratum3V R))
      (innerSL ℝ (erratum3ForceVec R)) (erratum3Q R) := by
  have hB : erratum3Q R 1 = Real.log (3 * R) := by simp [erratum3Q]
  have hφ : erratum3Q R 2 = 0 := by simp [erratum3Q]
  have hexpB : Real.exp (-2 * erratum3Q R 1) = 1 / (9 * R ^ 2) := by
    rw [hB, show (-2 : ℝ) * Real.log (3 * R) = Real.log ((3 * R) ^ (-2 : ℝ)) by
      rw [Real.log_rpow (by positivity)]]
    rw [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)]
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg, zpow_two]
    field_simp [ne_of_gt hR]
    ring
  have hd_B := ((hfd_coord 1 (erratum3Q R)).const_mul (-2 : ℝ)).exp
  have dexp1 := (hfd_coord 2 (erratum3Q R)).exp
  have dexp2 := ((hfd_coord 2 (erratum3Q R)).const_mul (-1 : ℝ)).exp
  have dsum := (dexp1.const_mul (1 : ℝ)).fun_add (dexp2.const_mul (1 : ℝ))
  have dsq := (dsum.pow 2).const_mul (1 / 2 : ℝ)
  have hd_W := (hasFDerivAt_const (𝕜 := ℝ) (1 * 1 : ℝ) (erratum3Q R)).fun_add dsq
  have hprod := hd_B.mul hd_W
  have htot := (hasFDerivAt_const (𝕜 := ℝ)
    ((1 / 3 : ℝ) * (erratum3V R 0) ^ 2 - (1 / 3 : ℝ) * (erratum3V R 1) ^ 2 + (erratum3V R 2) ^ 2)
    (erratum3Q R)).fun_sub hprod
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · rw [oneScalarQ0ZeroLagrangian_def]
    simp only [Pi.mul_apply]
    rw [show (-1 : ℝ) * y 2 = -y 2 by ring]
  · ext w
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, erratum3ForceVec]
    simp only [sub_apply, add_apply, smul_apply, zero_apply, coordProj_apply,
      mkConfig3_zero, mkConfig3_one, mkConfig3_two, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Nat.reduceSub, pow_one, star_trivial]
    rw [hφ, mul_zero, Real.exp_zero, hexpB]
    ring

/-- The explicit trajectory `(0, log(3 R), 0)` satisfies both the full Euler–Lagrange equations
of `oneScalarQ0ZeroLagrangian 1 1` and the zero-energy constraint `H_{Q₀=0} = 0` for every
`R > 0`. -/
theorem erratum3_trajectory_onShell {R : ℝ} (hR : 0 < R) :
    HasDerivAt erratum3Q (erratum3V R) R ∧
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ oneScalarQ0ZeroLagrangian 1 1 (erratum3Q s, u)) (erratum3V s))
        (fderiv ℝ (fun y ↦ oneScalarQ0ZeroLagrangian 1 1 (y, erratum3V R)) (erratum3Q R)) R ∧
      oneScalarQ0ZeroHamiltonian 1 1 (erratum3Gamma R) = 0 := by
  refine ⟨hasDerivAt_erratum3Q hR, ?_, ?_⟩
  · have hm : (fun s ↦ fderiv ℝ (fun u ↦ oneScalarQ0ZeroLagrangian 1 1 (erratum3Q s, u))
        (erratum3V s)) = fun s ↦ innerSL ℝ (oneScalarQ0ZeroMomentum (erratum3V s)) := by
      ext s w
      rw [(hasFDerivAt_erratumQ0_snd 1 1 (erratum3Q s) (erratum3V s)).fderiv]
    rw [hm, (hasFDerivAt_erratumQ0_fst hR).fderiv]
    have hinv : HasDerivAt (fun s ↦ -(2 / 3 : ℝ) * s⁻¹) (2 / (3 * R ^ 2)) R := by
      have hd := ((hasDerivAt_id' R).inv (ne_of_gt hR)).const_mul (-(2 / 3 : ℝ))
      refine hd.congr_deriv ?_
      ring
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 R := hasDerivAt_const R 0
    have hvec : HasDerivAt (fun s ↦ oneScalarQ0ZeroMomentum (erratum3V s))
        (erratum3ForceVec R) R := by
      refine (hasDerivAt_mkConfig3 h0 hinv h0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [oneScalarQ0ZeroMomentum_def, erratum3V]
    exact (innerSL ℝ).hasFDerivAt.comp_hasDerivAt R hvec
  · rw [oneScalarQ0ZeroHamiltonian_def, erratum3Gamma, oneScalarQ0ZeroMomentum_def]
    have hB : erratum3Q R 1 = Real.log (3 * R) := by simp [erratum3Q]
    have hφ : erratum3Q R 2 = 0 := by simp [erratum3Q]
    have hexpB : Real.exp (-2 * erratum3Q R 1) = 1 / (9 * R ^ 2) := by
      rw [hB, show (-2 : ℝ) * Real.log (3 * R) = Real.log ((3 * R) ^ (-2 : ℝ)) by
        rw [Real.log_rpow (by positivity)]]
      rw [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)]
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg, zpow_two]
      field_simp [ne_of_gt hR]
      ring
    simp only [erratum3V, mkConfig3_zero, mkConfig3_one, mkConfig3_two, hφ, neg_zero, Real.exp_zero,
      hexpB]
    field_simp [ne_of_gt hR]
    ring

/-- The printed `Q₀ = 0` current `(1902)` without factor `2` in front of the integral. -/
noncomputable def erratum3J3Paper (R : ℝ) : ℝ :=
  (erratum3Gamma R).2 1 -
    ∫ s in (1 : ℝ)..R, Real.exp (-2 * (erratum3Gamma s).1 1) *
      ((1 : ℝ) * 1 + (1 / 2 : ℝ) *
        (1 * Real.exp ((erratum3Gamma s).1 2) + 1 * Real.exp (-((erratum3Gamma s).1 2))) ^ 2)

private lemma erratum3_integrand_eq {s : ℝ} (hs : 0 < s) :
    Real.exp (-2 * (erratum3Gamma s).1 1) *
        ((1 : ℝ) * 1 + (1 / 2 : ℝ) *
          (1 * Real.exp ((erratum3Gamma s).1 2) +
            1 * Real.exp (-((erratum3Gamma s).1 2))) ^ 2) =
      1 / (3 * s ^ 2) := by
  have hB : (erratum3Gamma s).1 1 = Real.log (3 * s) := by simp [erratum3Gamma, erratum3Q]
  have hφ : (erratum3Gamma s).1 2 = 0 := by simp [erratum3Gamma, erratum3Q]
  rw [hB, hφ, neg_zero, Real.exp_zero]
  have hexp : Real.exp (-2 * Real.log (3 * s)) = 1 / (9 * s ^ 2) := by
    rw [show (-2 : ℝ) * Real.log (3 * s) = Real.log ((3 * s) ^ (-2 : ℝ)) by
      rw [Real.log_rpow (by positivity)]]
    rw [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)]
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg, zpow_two]
    field_simp [ne_of_gt hs]
    ring
  rw [hexp]
  field_simp [ne_of_gt hs]
  ring

/-- Along the global on-shell trajectory `erratum3Gamma`, the printed formula `(1902)` is strictly
non-constant (`J₃'(R) = 1 / (3 R²) ≠ 0` and `J₃(2) ≠ J₃(1)`), whereas `oneScalarQ0ZeroJ3` (with
factor `2`) satisfies `J₃'(R) = 0` and `J₃(2) = J₃(1)`. -/
theorem erratum3_current_counterexample {R : ℝ} (hR : 0 < R) :
    HasDerivAt erratum3J3Paper (1 / (3 * R ^ 2)) R ∧
      (1 / (3 * R ^ 2) ≠ 0) ∧
      erratum3J3Paper 2 ≠ erratum3J3Paper 1 ∧
      HasDerivAt (oneScalarQ0ZeroJ3 1 1 erratum3Gamma 1) 0 R ∧
      oneScalarQ0ZeroJ3 1 1 erratum3Gamma 1 2 = oneScalarQ0ZeroJ3 1 1 erratum3Gamma 1 1 := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-2 * (erratum3Gamma s).1 1) *
    ((1 : ℝ) * 1 + (1 / 2 : ℝ) *
      (1 * Real.exp ((erratum3Gamma s).1 2) + 1 * Real.exp (-((erratum3Gamma s).1 2))) ^ 2)
  have hint_fn : ∀ {x : ℝ}, 0 < x →
      ∫ s in (1 : ℝ)..x, f s = (1 / 3 : ℝ) * (1 - x⁻¹) := fun {x} hx ↦ by
    have hftc : ∫ s in (1 : ℝ)..x, (1 / (3 * s ^ 2)) = (1 / 3 : ℝ) * (1 - x⁻¹) := by
      have hd : ∀ s ∈ Set.uIcc (1 : ℝ) x,
          HasDerivAt (fun t ↦ -(1 / 3 : ℝ) * t⁻¹) (1 / (3 * s ^ 2)) s := fun s hs ↦ by
        have hs_pos : 0 < s := by
          rcases hs with ⟨h1, _⟩
          exact lt_of_lt_of_le (lt_min one_pos hx) h1
        have d := ((hasDerivAt_id' s).inv (ne_of_gt hs_pos)).const_mul (-(1 / 3 : ℝ))
        refine d.congr_deriv ?_
        field_simp [ne_of_gt hs_pos]
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ 1 / (3 * s ^ 2)) volume 1 x := by
        refine ContinuousOn.intervalIntegrable ?_
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (lt_min one_pos hx) hs.1
        exact (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs_pos.ne'))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
      ring
    have heq : Set.EqOn f (fun s ↦ 1 / (3 * s ^ 2)) (Set.uIcc 1 x) := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_min one_pos hx) hs.1
      exact erratum3_integrand_eq hs_pos
    rw [intervalIntegral.integral_congr heq, hftc]
  have hP_deriv : HasDerivAt (fun s ↦ (erratum3Gamma s).2 1) (2 / (3 * R ^ 2)) R := by
    have hd := ((hasDerivAt_id' R).inv (ne_of_gt hR)).const_mul (-(2 / 3 : ℝ))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [erratum3Gamma, oneScalarQ0ZeroMomentum_def, erratum3V]
    · field_simp [ne_of_gt hR]
  have hI_deriv : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * (1 - s⁻¹)) (1 / (3 * R ^ 2)) R := by
    have hd := ((hasDerivAt_const R (1 : ℝ)).fun_sub
      ((hasDerivAt_id' R).inv (ne_of_gt hR))).const_mul (1 / 3 : ℝ)
    refine hd.congr_deriv ?_
    field_simp [ne_of_gt hR]
    ring
  have hI_ev : ∀ᶠ s in 𝓝 R, ∫ t in (1 : ℝ)..s, f t = (1 / 3 : ℝ) * (1 - s⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hR] with s hs
    exact hint_fn hs
  have hI_d : HasDerivAt (fun s ↦ ∫ t in (1 : ℝ)..s, f t) (1 / (3 * R ^ 2)) R :=
    hI_deriv.congr_of_eventuallyEq hI_ev
  refine ⟨?_, by positivity, ?_, ?_, ?_⟩
  · refine (hP_deriv.fun_sub hI_d).congr_deriv ?_
    ring
  · have h2 : erratum3J3Paper 2 = -(1 / 2 : ℝ) := by
      dsimp only [erratum3J3Paper]
      rw [show ∫ s in (1 : ℝ)..(2 : ℝ), _ = (1 / 3 : ℝ) * (1 - (2 : ℝ)⁻¹)
        from hint_fn (by norm_num)]
      simp only [erratum3Gamma, oneScalarQ0ZeroMomentum_def, erratum3V, mkConfig3_one]
      norm_num
    have h1 : erratum3J3Paper 1 = -(2 / 3 : ℝ) := by
      dsimp only [erratum3J3Paper]
      rw [intervalIntegral.integral_same]
      simp [erratum3Gamma, oneScalarQ0ZeroMomentum_def, erratum3V]
    rw [h2, h1]; norm_num
  · refine ((hP_deriv.fun_sub (hI_d.const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [f]
      exact oneScalarQ0ZeroJ3_def 1 1 erratum3Gamma 1 s
    · ring
  · have h2 : oneScalarQ0ZeroJ3 1 1 erratum3Gamma 1 2 = -(2 / 3 : ℝ) := by
      rw [oneScalarQ0ZeroJ3_def,
        show ∫ s in (1 : ℝ)..(2 : ℝ), _ = (1 / 3 : ℝ) * (1 - (2 : ℝ)⁻¹) from hint_fn (by norm_num)]
      simp only [erratum3Gamma, oneScalarQ0ZeroMomentum_def, erratum3V, mkConfig3_one]
      norm_num
    have h1 : oneScalarQ0ZeroJ3 1 1 erratum3Gamma 1 1 = -(2 / 3 : ℝ) := by
      rw [oneScalarQ0ZeroJ3_def, intervalIntegral.integral_same]
      simp [erratum3Gamma, oneScalarQ0ZeroMomentum_def, erratum3V]
    rw [h2, h1]

end Erratum3

/-! ### 4. Erratum 4: Sign Discrepancy `J₂ = -P_C` in `h₀ = 0` (`fortschr.tex:1890`) -/

section Erratum4

/-- Logarithmic auxiliary function `L(R) = log(sqrt 3 / sinh(sqrt 3 * R))` for `R > 0`, solving
`L'' = exp(2 L) = (L')² - 3`. -/
noncomputable def erratum4L (R : ℝ) : ℝ :=
  Real.log (Real.sqrt 3 / Real.sinh (Real.sqrt 3 * R))

/-- Derivative `L'(R) = -sqrt 3 * cosh(sqrt 3 * R) / sinh(sqrt 3 * R)`. -/
noncomputable def erratum4L' (R : ℝ) : ℝ :=
  -Real.sqrt 3 * (Real.cosh (Real.sqrt 3 * R) / Real.sinh (Real.sqrt 3 * R))

/-- Explicit `h₀ = 0` configuration trajectory `(A_cal, B_tilde, ψ) = (2 R + L, R, R + L)` on
`R > 0`. -/
noncomputable def erratum4Q (R : ℝ) : Config3 :=
  mkConfig3 (2 * R + erratum4L R) R (R + erratum4L R)

/-- Velocity `(2 + L', 1, 1 + L')` of `erratum4Q`. -/
noncomputable def erratum4V (R : ℝ) : Config3 :=
  mkConfig3 (2 + erratum4L' R) 1 (1 + erratum4L' R)

/-- Phase-space trajectory `(q(R), P(R))` under `oneScalarH0ZeroMomentum`. -/
noncomputable def erratum4Gamma (R : ℝ) : Config3 × Config3 :=
  (erratum4Q R, oneScalarH0ZeroMomentum (erratum4V R))

/-- Pullback `(U, φ, ψ)` coordinates corresponding to `erratum4Q` via `oneScalarH0ZeroCoords`. -/
noncomputable def erratum4Q_UV (R : ℝ) : Config3 :=
  mkConfig3 ((3 / 2 : ℝ) * R + (1 / 2 : ℝ) * erratum4L R)
    ((1 / 2 : ℝ) * R + (1 / 2 : ℝ) * erratum4L R) (R + erratum4L R)

/-- Pullback `(U', φ', ψ')` velocity in the `R`-coordinate corresponding to `erratum4V`. -/
noncomputable def erratum4V_UV (R : ℝ) : Config3 :=
  mkConfig3 ((3 / 2 : ℝ) + (1 / 2 : ℝ) * erratum4L' R)
    ((1 / 2 : ℝ) + (1 / 2 : ℝ) * erratum4L' R) (1 + erratum4L' R)

private noncomputable def erratum4ForceVec (R : ℝ) : Config3 :=
  mkConfig3 (Real.exp (2 * erratum4L R)) 0 (-2 * Real.exp (2 * erratum4L R))

private lemma erratum4_trig_ids {R : ℝ} (hR : 0 < R) :
    0 < Real.sinh (Real.sqrt 3 * R) ∧
      HasDerivAt erratum4L (erratum4L' R) R ∧
      HasDerivAt erratum4L' (3 / Real.sinh (Real.sqrt 3 * R) ^ 2) R ∧
      Real.exp (2 * erratum4L R) = 3 / Real.sinh (Real.sqrt 3 * R) ^ 2 ∧
      erratum4L' R ^ 2 = Real.exp (2 * erratum4L R) + 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_pos : 0 < Real.sqrt 3 * R := mul_pos hs3_pos hR
  have hsh_pos : 0 < Real.sinh (Real.sqrt 3 * R) := Real.sinh_pos_iff.mpr hu_pos
  have harg_deriv : HasDerivAt (fun t ↦ Real.sqrt 3 * t) (Real.sqrt 3) R := by
    simpa using (hasDerivAt_id' R).const_mul (Real.sqrt 3)
  have hsh_deriv : HasDerivAt (fun t ↦ Real.sinh (Real.sqrt 3 * t))
      (Real.cosh (Real.sqrt 3 * R) * Real.sqrt 3) R := harg_deriv.sinh
  have hch_deriv : HasDerivAt (fun t ↦ Real.cosh (Real.sqrt 3 * t))
      (Real.sinh (Real.sqrt 3 * R) * Real.sqrt 3) R := harg_deriv.cosh
  have hL_deriv : HasDerivAt erratum4L (erratum4L' R) R := by
    have hq_pos : 0 < Real.sqrt 3 / Real.sinh (Real.sqrt 3 * R) := div_pos hs3_pos hsh_pos
    have hq := (hasDerivAt_const R (Real.sqrt 3)).fun_div hsh_deriv hsh_pos.ne'
    refine (hq.log hq_pos.ne').congr_deriv ?_
    dsimp only [erratum4L']
    field_simp [hs3_pos.ne', hsh_pos.ne']
    ring
  have hL'_deriv : HasDerivAt erratum4L' (3 / Real.sinh (Real.sqrt 3 * R) ^ 2) R := by
    have hq := (hch_deriv.fun_div hsh_deriv hsh_pos.ne').const_mul (-Real.sqrt 3)
    refine hq.congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt 3 * R)
    field_simp [hsh_pos.ne']
    rw [hs3_sq]
    linear_combination (3 : ℝ) * hcs
  have hexp : Real.exp (2 * erratum4L R) = 3 / Real.sinh (Real.sqrt 3 * R) ^ 2 := by
    have hq_pos : 0 < Real.sqrt 3 / Real.sinh (Real.sqrt 3 * R) := div_pos hs3_pos hsh_pos
    have hl : 2 * erratum4L R = Real.log ((Real.sqrt 3 / Real.sinh (Real.sqrt 3 * R)) ^ 2) := by
      dsimp only [erratum4L]
      rw [Real.log_pow]
      ring
    rw [hl, Real.exp_log (sq_pos_of_pos hq_pos), div_pow, hs3_sq]
  have hsq : erratum4L' R ^ 2 = Real.exp (2 * erratum4L R) + 3 := by
    rw [hexp, erratum4L']
    have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt 3 * R)
    rw [show (-Real.sqrt 3 * (Real.cosh (Real.sqrt 3 * R) / Real.sinh (Real.sqrt 3 * R))) ^ 2 =
        Real.sqrt 3 ^ 2 * Real.cosh (Real.sqrt 3 * R) ^ 2 / Real.sinh (Real.sqrt 3 * R) ^ 2
        by ring, hs3_sq]
    field_simp [hsh_pos.ne']
    linear_combination hcs
  exact ⟨hsh_pos, hL_deriv, hL'_deriv, hexp, hsq⟩

private lemma hasFDerivAt_erratumH0_snd (Q₀ h₁ : ℝ) (q v : Config3) :
    HasFDerivAt (fun u ↦ oneScalarH0ZeroLagrangian Q₀ h₁ (q, u))
      (innerSL ℝ (oneScalarH0ZeroMomentum v)) v := by
  have d0 := (hfd_coord 0 v).pow 2
  have d1 := (hfd_coord 1 v).pow 2
  have d2 := ((hfd_coord 2 v).pow 2).const_mul (2 : ℝ)
  have dc := hasFDerivAt_const (𝕜 := ℝ)
    (Q₀ ^ 2 * Real.exp (2 * q 0) - h₁ ^ 2 * Real.exp (-2 * q 0 + 4 * q 2)) v
  have hd := (((d0.fun_add d1).fun_sub d2).fun_add dc).const_mul (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · rw [oneScalarH0ZeroLagrangian_def]; ring
  · ext w
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, oneScalarH0ZeroMomentum_def]
    simp only [smul_apply, add_apply, sub_apply, coordProj_apply,
      mkConfig3_zero, mkConfig3_one, mkConfig3_two, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Nat.reduceSub, pow_one, star_trivial, add_zero]
    ring

private lemma hasFDerivAt_erratumH0_fst {R : ℝ} :
    HasFDerivAt (fun y ↦ oneScalarH0ZeroLagrangian 0 1 (y, erratum4V R))
      (innerSL ℝ (erratum4ForceVec R)) (erratum4Q R) := by
  have hexp : Real.exp (-2 * erratum4Q R 0 + 4 * erratum4Q R 2) =
      Real.exp (2 * erratum4L R) := by
    simp only [erratum4Q, mkConfig3_zero, mkConfig3_two]
    congr 1; ring
  have hlin := ((hfd_coord 0 (erratum4Q R)).const_mul (-2 : ℝ)).fun_add
    ((hfd_coord 2 (erratum4Q R)).const_mul (4 : ℝ))
  have hd_pot := hlin.exp.const_mul (-(1 / 2 : ℝ))
  have hkin := hasFDerivAt_const (𝕜 := ℝ)
    ((1 / 2 : ℝ) * ((erratum4V R 0) ^ 2 + (erratum4V R 1) ^ 2 - 2 * (erratum4V R 2) ^ 2))
    (erratum4Q R)
  refine ((hkin.fun_add hd_pot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
    |>.congr_fderiv ?_
  · rw [oneScalarH0ZeroLagrangian_def]; ring
  · ext w
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, erratum4ForceVec]
    simp only [add_apply, smul_apply, coordProj_apply, mkConfig3_zero, mkConfig3_one,
      mkConfig3_two, smul_eq_mul, star_trivial, zero_add]
    rw [hexp]
    ring

private lemma hasFDerivAt_erratum4Ham (z : Config3 × Config3) :
    HasFDerivAt (oneScalarH0ZeroHamiltonian 0 1)
      ((innerSL ℝ (mkConfig3 (-(Real.exp (-2 * z.1 0 + 4 * z.1 2))) 0
          (2 * Real.exp (-2 * z.1 0 + 4 * z.1 2)))).coprod
        (innerSL ℝ (oneScalarH0ZeroVelInv z.2))) z := by
  have hd_kin := (((((hfd_snd 0 z).pow 2).fun_add
    ((hfd_snd 1 z).pow 2)).fun_sub
    (((hfd_snd 2 z).pow 2).const_mul (1 / 2 : ℝ))).const_mul (1 / 2 : ℝ))
  have hd_pot := ((((hfd_fst 0 z).const_mul (-2 : ℝ)).fun_add
    ((hfd_fst 2 z).const_mul (4 : ℝ))).exp).const_mul (1 / 2 : ℝ)
  refine ((hd_kin.fun_add hd_pot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_))
    |>.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dv⟩ ↦ ?_)
  · rw [oneScalarH0ZeroHamiltonian_def]
    rw [show -2 * w.1 0 + 4 * w.1 2 = -(2 * w.1 0) + 4 * w.1 2 by ring]
    ring
  · rw [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [oneScalarH0ZeroVelInv_def, mkConfig3_zero, mkConfig3_one,
      mkConfig3_two, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', coordProj_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Nat.reduceSub, pow_one, star_trivial]
    rw [show -2 * z.1 0 + 4 * z.1 2 = -(2 * z.1 0) + 4 * z.1 2 by ring]
    ring

/-- The explicit `h₀ = 0` trajectory `erratum4Q` / `erratum4Gamma` for `(Q₀, h₁) = (0, 1)` pulls
back from `(erratum4Q_UV, erratum4V_UV)` via `oneScalarH0ZeroCoords`, satisfies both the full
Euler–Lagrange equations and Hamiltonian flow equation, and lies on `H_{h₀=0} = 0` for all
`R > 0`. -/
theorem erratum4_trajectory_onShell {R : ℝ} (hR : 0 < R) :
    oneScalarH0ZeroCoords (erratum4Q_UV R) = erratum4Q R ∧
      oneScalarH0ZeroCoords (erratum4V_UV R) = erratum4V R ∧
      HasDerivAt erratum4Q (erratum4V R) R ∧
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ oneScalarH0ZeroLagrangian 0 1 (erratum4Q s, u)) (erratum4V s))
        (fderiv ℝ (fun y ↦ oneScalarH0ZeroLagrangian 0 1 (y, erratum4V R)) (erratum4Q R)) R ∧
      HasDerivAt erratum4Gamma ((TauCeti.stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarH0ZeroHamiltonian 0 1) (erratum4Gamma R)) R ∧
      oneScalarH0ZeroHamiltonian 0 1 (erratum4Gamma R) = 0 := by
  obtain ⟨_, hL_d, hL'_d, hexp, hsq⟩ := erratum4_trig_ids hR
  have hQ_eq : oneScalarH0ZeroCoords (erratum4Q_UV R) = erratum4Q R := by
    rw [oneScalarH0ZeroCoords_def]
    apply cfg3_ext <;>
      simp only [erratum4Q_UV, erratum4Q, mkConfig3_zero, mkConfig3_one, mkConfig3_two] <;> ring
  have hV_eq : oneScalarH0ZeroCoords (erratum4V_UV R) = erratum4V R := by
    rw [oneScalarH0ZeroCoords_def]
    apply cfg3_ext <;>
      simp only [erratum4V_UV, erratum4V, mkConfig3_zero, mkConfig3_one, mkConfig3_two] <;> ring
  have hq : HasDerivAt erratum4Q (erratum4V R) R := by
    refine hasDerivAt_mkConfig3
      (((hasDerivAt_id' R).const_mul 2).fun_add hL_d |>.congr_deriv (by ring))
      (hasDerivAt_id' R) ((hasDerivAt_id' R).fun_add hL_d |>.congr_deriv (by ring))
  have hp_d : HasDerivAt (fun s ↦ oneScalarH0ZeroMomentum (erratum4V s))
      (erratum4ForceVec R) R := by
    have hL'' : HasDerivAt erratum4L' (Real.exp (2 * erratum4L R)) R := hexp ▸ hL'_d
    have h0 : HasDerivAt (fun s ↦ 2 + erratum4L' s) (Real.exp (2 * erratum4L R)) R := by
      simpa using (hasDerivAt_const R (2 : ℝ)).fun_add hL''
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 R := hasDerivAt_const R 1
    have h2 : HasDerivAt (fun s ↦ -2 * (1 + erratum4L' s)) (-2 * Real.exp (2 * erratum4L R)) R := by
      simpa using ((hasDerivAt_const R (1 : ℝ)).fun_add hL'').const_mul (-2 : ℝ)
    refine (hasDerivAt_mkConfig3 h0 h1 h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [oneScalarH0ZeroMomentum_def, erratum4V]
  have hEL : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ oneScalarH0ZeroLagrangian 0 1 (erratum4Q s, u)) (erratum4V s))
      (fderiv ℝ (fun y ↦ oneScalarH0ZeroLagrangian 0 1 (y, erratum4V R)) (erratum4Q R)) R := by
    have hm : (fun s ↦ fderiv ℝ (fun u ↦ oneScalarH0ZeroLagrangian 0 1 (erratum4Q s, u))
          (erratum4V s)) = fun s ↦ innerSL ℝ (oneScalarH0ZeroMomentum (erratum4V s)) := by
      ext s w
      rw [(hasFDerivAt_erratumH0_snd 0 1 (erratum4Q s) (erratum4V s)).fderiv]
    rw [hm, (hasFDerivAt_erratumH0_fst (R := R)).fderiv]
    exact (innerSL ℝ).hasFDerivAt.comp_hasDerivAt R hp_d
  have hham : HasDerivAt erratum4Gamma
      ((TauCeti.stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarH0ZeroHamiltonian 0 1) (erratum4Gamma R)) R := by
    have hfdH := hasFDerivAt_erratum4Ham (erratum4Gamma R)
    rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hfdH]
    have hvel : oneScalarH0ZeroVelInv (erratum4Gamma R).2 = erratum4V R := by
      apply cfg3_ext <;>
        simp [erratum4Gamma, oneScalarH0ZeroMomentum_def, oneScalarH0ZeroVelInv_def, erratum4V]
    have hforce : -(mkConfig3 (-(Real.exp (-2 * (erratum4Gamma R).1 0 + 4 * (erratum4Gamma R).1 2)))
        0 (2 * Real.exp (-2 * (erratum4Gamma R).1 0 + 4 * (erratum4Gamma R).1 2))) =
        erratum4ForceVec R := by
      have hexp' : Real.exp (-2 * (erratum4Gamma R).1 0 + 4 * (erratum4Gamma R).1 2) =
          Real.exp (2 * erratum4L R) := by
        simp only [erratum4Gamma, erratum4Q, mkConfig3_zero, mkConfig3_two]
        congr 1; ring
      rw [hexp']
      apply cfg3_ext <;>
        simp [erratum4ForceVec]
    rw [hvel, hforce]
    exact hq.prodMk hp_d
  have hH0 : oneScalarH0ZeroHamiltonian 0 1 (erratum4Gamma R) = 0 := by
    rw [oneScalarH0ZeroHamiltonian_def, erratum4Gamma, oneScalarH0ZeroMomentum_def]
    have hexp' : Real.exp (-2 * erratum4Q R 0 + 4 * erratum4Q R 2) =
        Real.exp (2 * erratum4L R) := by
      simp only [erratum4Q, mkConfig3_zero, mkConfig3_two]
      congr 1; ring
    simp only [erratum4V, mkConfig3_zero, mkConfig3_one, mkConfig3_two]
    rw [hexp']
    linear_combination (-(1 / 2 : ℝ)) * hsq
  exact ⟨hQ_eq, hV_eq, hq, hEL, hham, hH0⟩

/-- Refutation of printed `fortschr.tex:1890` (`"J₂ is precisely the current P_C"`): on the
global `H = 0` on-shell solution `erratum4Gamma` (`(Q₀, h₀, h₁) = (0, 0, 1)`), pulling back via
`dR = exp(-2 ψ) dr` gives positive coordinates `A > 0, B > 0` satisfying `H_{ABC} = 0`, with
`J₂ = (erratum4Gamma R).2 1 = 1` whereas `P_C = -1`, so `J₂ = -P_C` and `J₂ ≠ P_C`. -/
theorem erratum4_J2_eq_neg_PC_counterexample {R : ℝ} (hR : 0 < R) :
    let v_r := Real.exp (-2 * erratum4Q_UV R 2) • erratum4V_UV R
    let q_ABC := oneScalarToABC (erratum4Q_UV R)
    let v_ABC := oneScalarToABCVelocity (erratum4Q_UV R) v_r
    let P_ABC := oneScalarMomentum q_ABC v_ABC
    let J₂ := (erratum4Gamma R).2 1
    let P_C := P_ABC 2
    0 < q_ABC 0 ∧ 0 < q_ABC 1 ∧
      oneScalarHamiltonian 0 0 1 (q_ABC, P_ABC) = 0 ∧
      J₂ = 1 ∧ P_C = -1 ∧ J₂ = -P_C ∧ J₂ ≠ P_C := by
  intro v_r q_ABC v_ABC P_ABC J₂ P_C
  obtain ⟨_, _, _, _, hsq⟩ := erratum4_trig_ids hR
  have hA_pos : 0 < q_ABC 0 := by simp [q_ABC, Real.exp_pos]
  have hB_pos : 0 < q_ABC 1 := by simp [q_ABC, Real.exp_pos]
  have hJ2 : J₂ = 1 := by
    simp [J₂, erratum4Gamma, oneScalarH0ZeroMomentum_def, erratum4V]
  have hPC : P_C = -1 := by
    have hlink := oneScalarH0ZeroJ2_eq_neg_PC (erratum4Q_UV R) v_r
    have heq1 : Real.exp (2 * erratum4Q_UV R 2) * oneScalarH0ZeroCoords v_r 1 = 1 := by
      have hc : oneScalarH0ZeroCoords v_r 1 =
          Real.exp (-2 * erratum4Q_UV R 2) * oneScalarH0ZeroCoords (erratum4V_UV R) 1 := by
        simp only [oneScalarH0ZeroCoords_def, v_r, PiLp.smul_apply, smul_eq_mul, mkConfig3_one]
        ring
      have hV1 : oneScalarH0ZeroCoords (erratum4V_UV R) 1 = 1 := by
        simp only [oneScalarH0ZeroCoords_def, erratum4V_UV, mkConfig3_zero, mkConfig3_one,
          mkConfig3_two]
        ring
      rw [hc, hV1, mul_one, ← Real.exp_add, show 2 * erratum4Q_UV R 2 + -2 * erratum4Q_UV R 2 = 0
        by ring, Real.exp_zero]
    have hpc : P_C = oneScalarMomentum (oneScalarToABC (erratum4Q_UV R))
        (oneScalarToABCVelocity (erratum4Q_UV R) v_r) 2 := rfl
    linarith
  have hH_ABC : oneScalarHamiltonian 0 0 1 (q_ABC, P_ABC) = 0 := by
    have hleg := legendreHamiltonian_oneScalarLagrangian 0 0 1
      (z := (q_ABC, P_ABC)) hA_pos.ne' hB_pos.ne'
    have hinv : oneScalarVelocity (q_ABC, P_ABC) = v_ABC :=
      oneScalarVelocity_oneScalarMomentum hA_pos.ne' hB_pos.ne'
    have hham_eval : oneScalarHamiltonian 0 0 1 (q_ABC, P_ABC) =
        ⟪P_ABC, v_ABC⟫_ℝ - oneScalarLagrangian 0 0 1 (q_ABC, v_ABC) := by
      rw [← hleg, TauCeti.legendreHamiltonian_apply, LinearIsometryEquiv.symm_apply_apply, hinv]
      change ⟪P_ABC, v_ABC⟫_ℝ - oneScalarLagrangian 0 0 1 (q_ABC, v_ABC) = _
      rfl
    have he1 : ⟪P_ABC, v_ABC⟫_ℝ - oneScalarLagrangian 0 0 1 (q_ABC, v_ABC) =
        -(1 / 2 : ℝ) * (v_ABC 0 * v_ABC 1) -
        (1 / 2 : ℝ) * (v_ABC 0 * q_ABC 1 + q_ABC 0 * v_ABC 1) * v_ABC 2 +
        (1 / 2 : ℝ) * q_ABC 0 * q_ABC 1 * (v_ABC 2) ^ 2 +
        (1 / 2 : ℝ) * (q_ABC 1) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        oneScalarLagrangian_def]
      simp only [P_ABC, oneScalarMomentum_zero, oneScalarMomentum_one, oneScalarMomentum_two,
        star_trivial]
      ring
    have hv0 : v_ABC 0 = Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 0 * (3 + 2 * erratum4L' R) := by
      simp only [v_ABC, v_r, q_ABC, oneScalarToABC_zero, oneScalarToABCVelocity_zero, erratum4V_UV,
        PiLp.smul_apply, smul_eq_mul, mkConfig3_zero, mkConfig3_one, mkConfig3_two]
      ring
    have hv1 : v_ABC 1 = -Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 1 := by
      simp only [v_ABC, v_r, q_ABC, oneScalarToABC_one, oneScalarToABCVelocity_one, erratum4V_UV,
        PiLp.smul_apply, smul_eq_mul, mkConfig3_zero, mkConfig3_one, mkConfig3_two]
      ring
    have hv2 : v_ABC 2 = Real.exp (-2 * erratum4Q_UV R 2) * erratum4L' R := by
      simp only [v_ABC, v_r, oneScalarToABCVelocity_two, erratum4V_UV,
        PiLp.smul_apply, smul_eq_mul, mkConfig3_zero, mkConfig3_one, mkConfig3_two]
      ring
    have hAB : q_ABC 0 * q_ABC 1 = Real.exp (2 * erratum4Q_UV R 2) := by
      simp only [q_ABC, oneScalarToABC_zero, oneScalarToABC_one, ← Real.exp_add]
      congr 1; ring
    have hB2 : (q_ABC 1) ^ 2 =
        Real.exp (-2 * erratum4Q_UV R 2) * Real.exp (2 * erratum4L R) := by
      simp only [q_ABC, oneScalarToABC_one, sq, ← Real.exp_add, erratum4Q_UV, mkConfig3_zero,
        mkConfig3_one, mkConfig3_two]
      congr 1; ring
    have hexp_inv : Real.exp (2 * erratum4Q_UV R 2) * Real.exp (-2 * erratum4Q_UV R 2) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    rw [hham_eval, he1, hv0, hv1, hv2]
    have hkin_calc : -(1 / 2 : ℝ) *
        ((Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 0 * (3 + 2 * erratum4L' R)) *
          (-Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 1)) -
        (1 / 2 : ℝ) *
          ((Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 0 * (3 + 2 * erratum4L' R)) * q_ABC 1 +
            q_ABC 0 * (-Real.exp (-2 * erratum4Q_UV R 2) * q_ABC 1)) *
          (Real.exp (-2 * erratum4Q_UV R 2) * erratum4L' R) +
        (1 / 2 : ℝ) * q_ABC 0 * q_ABC 1 *
          (Real.exp (-2 * erratum4Q_UV R 2) * erratum4L' R) ^ 2 =
        Real.exp (-2 * erratum4Q_UV R 2) *
          (q_ABC 0 * q_ABC 1 * Real.exp (-2 * erratum4Q_UV R 2)) *
          ((1 / 2 : ℝ) * (3 - erratum4L' R ^ 2)) := by ring
    rw [hkin_calc, hAB, hexp_inv, mul_one, hB2]
    linear_combination (-(1 / 2 : ℝ) * Real.exp (-2 * erratum4Q_UV R 2)) * hsq
  refine ⟨hA_pos, hB_pos, hH_ABC, hJ2, hPC, ?_, ?_⟩
  · rw [hJ2, hPC]; norm_num
  · rw [hJ2, hPC]; norm_num

end Erratum4

end Papers.arxiv_2404_18247
