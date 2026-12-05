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

public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2412_05399.LaplaceSpectralODE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Continuous Spectra for Hyperbolic Systems: Case 2 (Non-Diagonal Constant Coupling)

Formalization of Section 4.2 (Case 2: constant coefficients with non-diagonal coupling matrix) of
Brittany A. Erickson, `arXiv:2412.05399v3`, together with explicit witnesses showing that
non-reflecting boundaries `R₀ * R_L = 0` can still support continuous eigenmodes in coupled
Case 2 systems.

## Source correspondence

- `main.tex` (`arXiv:2412.05399v3`):
  - Section 4.2 (Case 2): discriminant, eigenvalues, eigenvectors, `\eqref{eqn: detA}`,
    `\eqref{eqn: root2}`, `s₀`, `\eqref{eqn: hard}`, `s_n^±`, repeated-eigenvalue solution,
    `\eqref{eqn: detA_case2}`, and `\eqref{eqn: case2root}`, plus the full reflective
    characterization `isContinuousEigenmode_case2_refl_iff`.
  - Non-reflecting boundary witnesses: `case2BCMatrix_det_ne_zero_of_mul_eq_zero_of_exp_eq`,
    `disproof_appendixA_detA3_implication`, `disproof_appendixA_case2_no_spectrum`, and
    `disproof_case2_repeated_no_spectrum_of_mul_eq_zero` (demonstrating that unlike Case 1,
    `R₀ * R_L = 0` does not preclude Case 2 continuous eigenmodes).
-/

public section

namespace Papers.arxiv_2412_05399

open Set
open scoped Matrix

private lemma hasDerivAt_cexp_const_mul (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * y)) (lam * Complex.exp (lam * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ lam * y) lam x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_eig_comb {M : Matrix (Fin 2) (Fin 2) ℂ} {lam₁ lam₂ C₁ C₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (x : ℝ) (hv₁ : M *ᵥ v₁ = lam₁ • v₁) (hv₂ : M *ᵥ v₂ = lam₂ • v₂) :
    HasDerivAt (fun y : ℝ ↦ C₁ • (Complex.exp (lam₁ * y) • v₁) +
        C₂ • (Complex.exp (lam₂ * y) • v₂))
      (M *ᵥ (C₁ • (Complex.exp (lam₁ * x) • v₁) + C₂ • (Complex.exp (lam₂ * x) • v₂))) x := by
  have h1 := ((hasDerivAt_cexp_const_mul lam₁ x).const_mul C₁).smul_const v₁
  have h2 := ((hasDerivAt_cexp_const_mul lam₂ x).const_mul C₂).smul_const v₂
  have hfun : (fun y : ℝ ↦ C₁ • (Complex.exp (lam₁ * y) • v₁) +
      C₂ • (Complex.exp (lam₂ * y) • v₂)) = fun y : ℝ ↦
      (C₁ * Complex.exp (lam₁ * y)) • v₁ + (C₂ * Complex.exp (lam₂ * y)) • v₂ := by
    funext y; simp only [smul_smul]
  rw [hfun]; refine (h1.add h2).congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hv₁, hv₂]; simp only [smul_smul]; ring_nf

private lemma hasDerivAt_cexp_mul_affine (lam p q : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * y) * (p + q * y))
      (Complex.exp (lam * x) * (lam * (p + q * x) + q)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ p + q * y) q x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul q).const_add p
  refine ((hasDerivAt_cexp_const_mul lam x).mul hlin).congr_deriv ?_; ring

private lemma eq_eig_comb_of_hasDerivWithinAt {a b c d cBar L : ℝ} {s lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hL : 0 ≤ L) (hcBar : cBar ≠ 0)
    (hv₁ : ∀ x, charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ v₁ = lam₁ • v₁)
    (hv₂ : ∀ x, charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ v₂ = lam₂ • v₂)
    (hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0) {What : ℝ → Fin 2 → ℂ}
    (hderiv : ∀ x ∈ Icc 0 L, HasDerivWithinAt What (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ What x) (Icc 0 L) x) :
    ∃! p : ℂ × ℂ, ∀ x ∈ Icc 0 L,
      What x = p.1 • (Complex.exp (lam₁ * x) • v₁) + p.2 • (Complex.exp (lam₂ * x) • v₂) := by
  let det := v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1
  let C₁ : ℂ := (What 0 0 * v₂ 1 - What 0 1 * v₂ 0) / det
  let C₂ : ℂ := (v₁ 0 * What 0 1 - v₁ 1 * What 0 0) / det
  have hinv : det * det⁻¹ = 1 := mul_inv_cancel₀ hdet
  refine ⟨(C₁, C₂), ?_, ?_⟩
  · have hinit : What 0 = C₁ • (Complex.exp (lam₁ * (0 : ℝ)) • v₁) +
        C₂ • (Complex.exp (lam₂ * (0 : ℝ)) • v₂) := by
      rw [funext_iff, Fin.forall_fin_two]
      constructor <;> simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, C₁, C₂, div_eq_mul_inv]
      · linear_combination -What 0 0 * hinv
      · linear_combination -What 0 1 * hinv
    exact eq_of_hasDerivWithinAt_charSystemMatrix continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ hcBar) hderiv
      (fun x _ ↦ (hasDerivAt_eig_comb x (hv₁ x) (hv₂ x)).hasDerivWithinAt)
      (left_mem_Icc.mpr hL) hinit
  · rintro ⟨D₁, D₂⟩ hD
    have h0 := hD 0 (left_mem_Icc.mpr hL)
    have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
    have h01 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h00 h01
    refine Prod.ext ?_ ?_
    · rw [← mul_one D₁, ← hinv]; dsimp only [C₁, div_eq_mul_inv]
      linear_combination det⁻¹ * (-v₂ 1 * h00 + v₂ 0 * h01)
    · rw [← mul_one D₂, ← hinv]; dsimp only [C₂, div_eq_mul_inv]
      linear_combination det⁻¹ * (-v₁ 0 * h01 + v₁ 1 * h00)

/-! ### 1. Discriminant and Eigenvalues -/

section DiscriminantEigenvalues

/-- Discriminant of the constant-coefficient Case 2 system matrix `M(s)`. -/
noncomputable def case2Disc (a b c d cBar : ℝ) (s : ℂ) : ℂ := (((a : ℂ) - d) / cBar) ^ 2 -
  4 * (((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) / (cBar : ℂ) ^ 2)

/-- Definitional unfolding of `case2Disc`. -/
theorem case2Disc_def (a b c d cBar : ℝ) (s : ℂ) : case2Disc a b c d cBar s =
    (((a : ℂ) - d) / cBar) ^ 2 -
      4 * (((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) / (cBar : ℂ) ^ 2) := by rfl

/-- Factored form of `case2Disc` in terms of `(s - (a + d) / 2) ^ 2 - b * c`. -/
theorem case2Disc_eq (a b c d cBar : ℝ) (hcBar : cBar ≠ 0) (s : ℂ) : case2Disc a b c d cBar s =
    4 * ((s - ((a : ℂ) + d) / 2) ^ 2 - (b : ℂ) * c) / (cBar : ℂ) ^ 2 := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  simp only [case2Disc_def]; field_simp [hc]; ring

/-- Vanishing of `case2Disc` characterizes `(s - (a + d) / 2) ^ 2 = b * c`. -/
theorem case2Disc_eq_zero_iff (a b c d cBar : ℝ) (hcBar : cBar ≠ 0) (s : ℂ) :
    case2Disc a b c d cBar s = 0 ↔ (s - ((a : ℂ) + d) / 2) ^ 2 = (b : ℂ) * c := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  rw [case2Disc_eq a b c d cBar hcBar s, div_eq_zero_iff, mul_eq_zero]
  simp [pow_ne_zero 2 hc, sub_eq_zero]

/-- First eigenvalue `λ₁(s)` of the Case 2 system matrix `M(s)`. -/
noncomputable def case2Eig1 (a b c d cBar : ℝ) (s : ℂ) : ℂ :=
  -((a : ℂ) - d) / (2 * cBar) + (case2Disc a b c d cBar s).sqrt / 2

/-- Definitional unfolding of `case2Eig1`. -/
theorem case2Eig1_def (a b c d cBar : ℝ) (s : ℂ) : case2Eig1 a b c d cBar s =
    -((a : ℂ) - d) / (2 * cBar) + (case2Disc a b c d cBar s).sqrt / 2 := by rfl

/-- Second eigenvalue `λ₂(s)` of the Case 2 system matrix `M(s)`. -/
noncomputable def case2Eig2 (a b c d cBar : ℝ) (s : ℂ) : ℂ :=
  -((a : ℂ) - d) / (2 * cBar) - (case2Disc a b c d cBar s).sqrt / 2

/-- Definitional unfolding of `case2Eig2`. -/
theorem case2Eig2_def (a b c d cBar : ℝ) (s : ℂ) : case2Eig2 a b c d cBar s =
    -((a : ℂ) - d) / (2 * cBar) - (case2Disc a b c d cBar s).sqrt / 2 := by rfl

/-- Trace identity `λ₁ + λ₂ = (d - a) / cBar`. -/
theorem case2Eig1_add_case2Eig2 (a b c d cBar : ℝ) (s : ℂ) :
    case2Eig1 a b c d cBar s + case2Eig2 a b c d cBar s = ((d : ℂ) - a) / cBar := by
  simp only [case2Eig1_def, case2Eig2_def]; ring

/-- Determinant identity `λ₁ * λ₂ = (b * c - (a - s) * (d - s)) / cBar ^ 2`. -/
theorem case2Eig1_mul_case2Eig2 (a b c d cBar : ℝ) (s : ℂ) :
    case2Eig1 a b c d cBar s * case2Eig2 a b c d cBar s =
      ((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) / (cBar : ℂ) ^ 2 := by
  simp only [case2Eig1_def, case2Eig2_def]
  have hsq : (case2Disc a b c d cBar s).sqrt ^ 2 = case2Disc a b c d cBar s := Complex.sq_sqrt _
  have hcalc : (-((a : ℂ) - d) / (2 * cBar) + (case2Disc a b c d cBar s).sqrt / 2) *
      (-((a : ℂ) - d) / (2 * cBar) - (case2Disc a b c d cBar s).sqrt / 2) =
      (-((a : ℂ) - d) / (2 * cBar)) ^ 2 - (case2Disc a b c d cBar s).sqrt ^ 2 / 4 := by ring
  rw [hcalc, hsq, case2Disc_def]
  by_cases hc : (cBar : ℂ) = 0 <;> [simp [hc]; (field_simp [hc]; ring)]

/-- Difference of the Case 2 eigenvalues equals `(case2Disc a b c d cBar s).sqrt`. -/
theorem case2Eig1_sub_case2Eig2 (a b c d cBar : ℝ) (s : ℂ) :
    case2Eig1 a b c d cBar s - case2Eig2 a b c d cBar s = (case2Disc a b c d cBar s).sqrt := by
  simp only [case2Eig1_def, case2Eig2_def]; ring

/-- Squared difference identity `(λ₁ - λ₂) ^ 2 = case2Disc`. -/
theorem case2Eig1_sub_case2Eig2_sq (a b c d cBar : ℝ) (s : ℂ) :
    (case2Eig1 a b c d cBar s - case2Eig2 a b c d cBar s) ^ 2 = case2Disc a b c d cBar s := by
  rw [case2Eig1_sub_case2Eig2, Complex.sq_sqrt]

/-- Distinctness of the Case 2 eigenvalues is equivalent to `case2Disc ≠ 0`. -/
theorem case2Eig1_ne_case2Eig2_iff (a b c d cBar : ℝ) (s : ℂ) :
    case2Eig1 a b c d cBar s ≠ case2Eig2 a b c d cBar s ↔ case2Disc a b c d cBar s ≠ 0 := by
  rw [ne_eq, ← sub_eq_zero, not_iff_not, ← case2Eig1_sub_case2Eig2_sq, sq_eq_zero_iff]

private lemma charPoly_case2Eig (a b c d cBar : ℝ) (s lam : ℂ)
    (h : lam = case2Eig1 a b c d cBar s ∨ lam = case2Eig2 a b c d cBar s) :
    lam ^ 2 - (((d : ℂ) - a) / cBar) * lam +
      ((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) / (cBar : ℂ) ^ 2 = 0 := by
  rw [← case2Eig1_add_case2Eig2 a b c d cBar s, ← case2Eig1_mul_case2Eig2 a b c d cBar s]
  rcases h with rfl | rfl <;> ring

private lemma case2Eig_vieta (a b c d cBar : ℝ) (hcBar : cBar ≠ 0) (s : ℂ) :
    (case2Eig1 a b c d cBar s + case2Eig2 a b c d cBar s) * cBar = (d : ℂ) - a ∧
      case2Eig1 a b c d cBar s * case2Eig2 a b c d cBar s * (cBar : ℂ) ^ 2 =
        (b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s) := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  exact ⟨by rw [case2Eig1_add_case2Eig2, div_mul_cancel₀ _ hc],
    by rw [case2Eig1_mul_case2Eig2, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]⟩

end DiscriminantEigenvalues

/-! ### 2. Distinct-Eigenvalue Regime -/

section DistinctEigenvalues

/-- First eigenvector `v₁` of `M(s)` when `b ≠ 0`. -/
noncomputable def case2Eigvec1 (a b c d cBar : ℝ) (s : ℂ) : Fin 2 → ℂ :=
  ![1, (-((a : ℂ) - s) - case2Eig1 a b c d cBar s * cBar) / b]

/-- Definitional unfolding of `case2Eigvec1`. -/
theorem case2Eigvec1_def (a b c d cBar : ℝ) (s : ℂ) : case2Eigvec1 a b c d cBar s =
    ![1, (-((a : ℂ) - s) - case2Eig1 a b c d cBar s * cBar) / b] := by rfl

/-- First coordinate of `case2Eigvec1`. -/
@[simp] theorem case2Eigvec1_apply_zero (a b c d cBar : ℝ) (s : ℂ) :
    case2Eigvec1 a b c d cBar s 0 = 1 := by rfl

/-- Second coordinate of `case2Eigvec1`. -/
@[simp] theorem case2Eigvec1_apply_one (a b c d cBar : ℝ) (s : ℂ) :
    case2Eigvec1 a b c d cBar s 1 = (-((a : ℂ) - s) - case2Eig1 a b c d cBar s * cBar) / b := by
  rfl

/-- Second eigenvector `v₂` of `M(s)` when `b ≠ 0`. -/
noncomputable def case2Eigvec2 (a b c d cBar : ℝ) (s : ℂ) : Fin 2 → ℂ :=
  ![1, (-((a : ℂ) - s) - case2Eig2 a b c d cBar s * cBar) / b]

/-- Definitional unfolding of `case2Eigvec2`. -/
theorem case2Eigvec2_def (a b c d cBar : ℝ) (s : ℂ) : case2Eigvec2 a b c d cBar s =
    ![1, (-((a : ℂ) - s) - case2Eig2 a b c d cBar s * cBar) / b] := by rfl

/-- First coordinate of `case2Eigvec2`. -/
@[simp] theorem case2Eigvec2_apply_zero (a b c d cBar : ℝ) (s : ℂ) :
    case2Eigvec2 a b c d cBar s 0 = 1 := by rfl

/-- Second coordinate of `case2Eigvec2`. -/
@[simp] theorem case2Eigvec2_apply_one (a b c d cBar : ℝ) (s : ℂ) :
    case2Eigvec2 a b c d cBar s 1 = (-((a : ℂ) - s) - case2Eig2 a b c d cBar s * cBar) / b := by
  rfl

private lemma charSystemMatrix_mulVec_eigvec (a b c d cBar x : ℝ) (s lam : ℂ) (hb : b ≠ 0)
    (hcBar : cBar ≠ 0) (h : lam = case2Eig1 a b c d cBar s ∨ lam = case2Eig2 a b c d cBar s) :
    charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        ![1, (-((a : ℂ) - s) - lam * cBar) / b] =
      lam • ![1, (-((a : ℂ) - s) - lam * cBar) / b] := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hcC : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hpoly : lam ^ 2 * (cBar : ℂ) ^ 2 - ((d : ℂ) - a) * lam * cBar +
      ((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) = 0 := by
    have hm := congrArg (· * (cBar : ℂ) ^ 2) (charPoly_case2Eig a b c d cBar s lam h)
    field_simp [hcC] at hm; linear_combination hm
  rw [funext_iff, Fin.forall_fin_two]
  constructor <;> simp only [charSystemMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hbC, hcC]
  · ring
  · linear_combination hpoly

/-- `case2Eigvec1` is a `case2Eig1`-eigenvector of `M(s)` when `b ≠ 0` and `cBar ≠ 0`. -/
theorem charSystemMatrix_mulVec_case2Eigvec1 (a b c d cBar x : ℝ) (s : ℂ) (hb : b ≠ 0)
    (hcBar : cBar ≠ 0) : charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ case2Eigvec1 a b c d cBar s =
      case2Eig1 a b c d cBar s • case2Eigvec1 a b c d cBar s :=
  charSystemMatrix_mulVec_eigvec a b c d cBar x s (case2Eig1 a b c d cBar s) hb hcBar (Or.inl rfl)

/-- `case2Eigvec2` is a `case2Eig2`-eigenvector of `M(s)` when `b ≠ 0` and `cBar ≠ 0`. -/
theorem charSystemMatrix_mulVec_case2Eigvec2 (a b c d cBar x : ℝ) (s : ℂ) (hb : b ≠ 0)
    (hcBar : cBar ≠ 0) : charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ case2Eigvec2 a b c d cBar s =
      case2Eig2 a b c d cBar s • case2Eigvec2 a b c d cBar s :=
  charSystemMatrix_mulVec_eigvec a b c d cBar x s (case2Eig2 a b c d cBar s) hb hcBar (Or.inr rfl)

/-- When `b ≠ 0`, `cBar ≠ 0`, and `case2Disc ≠ 0`, `v₁⁽²⁾ ≠ v₂⁽²⁾`. -/
theorem case2Eigvec1_snd_ne_case2Eigvec2_snd (a b c d cBar : ℝ) (s : ℂ) (hb : b ≠ 0)
    (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s ≠ 0) :
    case2Eigvec1 a b c d cBar s 1 ≠ case2Eigvec2 a b c d cBar s 1 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hcC : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  intro heq; apply (case2Eig1_ne_case2Eig2_iff a b c d cBar s).mpr hdisc
  simp only [case2Eigvec1_apply_one, case2Eigvec2_apply_one] at heq
  have heq' := congrArg (· * (b : ℂ)) heq
  rw [div_mul_cancel₀ _ hbC, div_mul_cancel₀ _ hbC] at heq'
  exact mul_right_cancel₀ hcC (by linear_combination -heq')

/-- Dual first eigenvector `v₁_alt` of `M(s)` when `c ≠ 0`. -/
noncomputable def case2EigvecAlt1 (a b c d cBar : ℝ) (s : ℂ) : Fin 2 → ℂ :=
  ![(case2Eig1 a b c d cBar s * cBar - ((d : ℂ) - s)) / c, 1]

/-- Definitional unfolding of `case2EigvecAlt1`. -/
theorem case2EigvecAlt1_def (a b c d cBar : ℝ) (s : ℂ) : case2EigvecAlt1 a b c d cBar s =
    ![(case2Eig1 a b c d cBar s * cBar - ((d : ℂ) - s)) / c, 1] := by rfl

/-- First coordinate of `case2EigvecAlt1`. -/
@[simp] theorem case2EigvecAlt1_apply_zero (a b c d cBar : ℝ) (s : ℂ) :
    case2EigvecAlt1 a b c d cBar s 0 = (case2Eig1 a b c d cBar s * cBar - ((d : ℂ) - s)) / c := by
  rfl

/-- Second coordinate of `case2EigvecAlt1`. -/
@[simp] theorem case2EigvecAlt1_apply_one (a b c d cBar : ℝ) (s : ℂ) :
    case2EigvecAlt1 a b c d cBar s 1 = 1 := by rfl

/-- Dual second eigenvector `v₂_alt` of `M(s)` when `c ≠ 0`. -/
noncomputable def case2EigvecAlt2 (a b c d cBar : ℝ) (s : ℂ) : Fin 2 → ℂ :=
  ![(case2Eig2 a b c d cBar s * cBar - ((d : ℂ) - s)) / c, 1]

/-- Definitional unfolding of `case2EigvecAlt2`. -/
theorem case2EigvecAlt2_def (a b c d cBar : ℝ) (s : ℂ) : case2EigvecAlt2 a b c d cBar s =
    ![(case2Eig2 a b c d cBar s * cBar - ((d : ℂ) - s)) / c, 1] := by rfl

/-- First coordinate of `case2EigvecAlt2`. -/
@[simp] theorem case2EigvecAlt2_apply_zero (a b c d cBar : ℝ) (s : ℂ) :
    case2EigvecAlt2 a b c d cBar s 0 = (case2Eig2 a b c d cBar s * cBar - ((d : ℂ) - s)) / c := by
  rfl

/-- Second coordinate of `case2EigvecAlt2`. -/
@[simp] theorem case2EigvecAlt2_apply_one (a b c d cBar : ℝ) (s : ℂ) :
    case2EigvecAlt2 a b c d cBar s 1 = 1 := by rfl

private lemma charSystemMatrix_mulVec_eigvecAlt (a b c d cBar x : ℝ) (s lam : ℂ) (hc : c ≠ 0)
    (hcBar : cBar ≠ 0) (h : lam = case2Eig1 a b c d cBar s ∨ lam = case2Eig2 a b c d cBar s) :
    charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        ![(lam * cBar - ((d : ℂ) - s)) / c, 1] =
      lam • ![(lam * cBar - ((d : ℂ) - s)) / c, 1] := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hcBarC : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hpoly : lam ^ 2 * (cBar : ℂ) ^ 2 - ((d : ℂ) - a) * lam * cBar +
      ((b : ℂ) * c - ((a : ℂ) - s) * ((d : ℂ) - s)) = 0 := by
    have hm := congrArg (· * (cBar : ℂ) ^ 2) (charPoly_case2Eig a b c d cBar s lam h)
    field_simp [hcBarC] at hm; linear_combination hm
  rw [funext_iff, Fin.forall_fin_two]
  constructor <;> simp only [charSystemMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hcC, hcBarC]
  · linear_combination -hpoly
  · ring

/-- `case2EigvecAlt1` is a `case2Eig1`-eigenvector of `M(s)` when `c ≠ 0` and `cBar ≠ 0`. -/
theorem charSystemMatrix_mulVec_case2EigvecAlt1 (a b c d cBar x : ℝ) (s : ℂ) (hc : c ≠ 0)
    (hcBar : cBar ≠ 0) : charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ case2EigvecAlt1 a b c d cBar s =
      case2Eig1 a b c d cBar s • case2EigvecAlt1 a b c d cBar s :=
  charSystemMatrix_mulVec_eigvecAlt a b c d cBar x s (case2Eig1 a b c d cBar s) hc hcBar
    (Or.inl rfl)

/-- `case2EigvecAlt2` is a `case2Eig2`-eigenvector of `M(s)` when `c ≠ 0` and `cBar ≠ 0`. -/
theorem charSystemMatrix_mulVec_case2EigvecAlt2 (a b c d cBar x : ℝ) (s : ℂ) (hc : c ≠ 0)
    (hcBar : cBar ≠ 0) : charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ case2EigvecAlt2 a b c d cBar s =
      case2Eig2 a b c d cBar s • case2EigvecAlt2 a b c d cBar s :=
  charSystemMatrix_mulVec_eigvecAlt a b c d cBar x s (case2Eig2 a b c d cBar s) hc hcBar
    (Or.inr rfl)

/-- When `c ≠ 0`, `cBar ≠ 0`, and `case2Disc ≠ 0`, `v₁_alt⁽¹⁾ ≠ v₂_alt⁽¹⁾`. -/
theorem case2EigvecAlt1_fst_ne_case2EigvecAlt2_fst (a b c d cBar : ℝ) (s : ℂ) (hc : c ≠ 0)
    (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s ≠ 0) :
    case2EigvecAlt1 a b c d cBar s 0 ≠ case2EigvecAlt2 a b c d cBar s 0 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hcBarC : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  intro heq; apply (case2Eig1_ne_case2Eig2_iff a b c d cBar s).mpr hdisc
  simp only [case2EigvecAlt1_apply_zero, case2EigvecAlt2_apply_zero] at heq
  have heq' := congrArg (· * (c : ℂ)) heq
  rw [div_mul_cancel₀ _ hcC, div_mul_cancel₀ _ hcC] at heq'
  exact mul_right_cancel₀ hcBarC (by linear_combination heq')

/-- General solution for the Case 2 ODE in the distinct-eigenvalue regime when `b ≠ 0`. -/
noncomputable def case2DistinctSol (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  C₁ • (Complex.exp (case2Eig1 a b c d cBar s * x) • case2Eigvec1 a b c d cBar s) +
    C₂ • (Complex.exp (case2Eig2 a b c d cBar s * x) • case2Eigvec2 a b c d cBar s)

/-- Definitional unfolding of `case2DistinctSol`. -/
theorem case2DistinctSol_def (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSol a b c d cBar s C₁ C₂ x =
      C₁ • (Complex.exp (case2Eig1 a b c d cBar s * x) • case2Eigvec1 a b c d cBar s) +
        C₂ • (Complex.exp (case2Eig2 a b c d cBar s * x) • case2Eigvec2 a b c d cBar s) := by
  rfl

/-- Evaluation of `case2DistinctSol` at `x = 0`. -/
@[simp] theorem case2DistinctSol_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) :
    case2DistinctSol a b c d cBar s C₁ C₂ 0 =
      C₁ • case2Eigvec1 a b c d cBar s + C₂ • case2Eigvec2 a b c d cBar s := by
  simp [case2DistinctSol_def]

/-- First coordinate of `case2DistinctSol`. -/
@[simp] theorem case2DistinctSol_apply_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSol a b c d cBar s C₁ C₂ x 0 = C₁ * Complex.exp (case2Eig1 a b c d cBar s * x) +
      C₂ * Complex.exp (case2Eig2 a b c d cBar s * x) := by simp [case2DistinctSol_def]

/-- Second coordinate of `case2DistinctSol`. -/
@[simp] theorem case2DistinctSol_apply_one (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSol a b c d cBar s C₁ C₂ x 1 =
      C₁ * Complex.exp (case2Eig1 a b c d cBar s * x) * case2Eigvec1 a b c d cBar s 1 +
        C₂ * Complex.exp (case2Eig2 a b c d cBar s * x) * case2Eigvec2 a b c d cBar s 1 := by
  simp [case2DistinctSol_def, mul_assoc]

/-- `case2DistinctSol` satisfies the Case 2 ODE everywhere on `ℝ` (`b ≠ 0`, `cBar ≠ 0`). -/
theorem hasDerivAt_case2DistinctSol (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) (hb : b ≠ 0)
    (hcBar : cBar ≠ 0) : HasDerivAt (case2DistinctSol a b c d cBar s C₁ C₂) (charSystemMatrix
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        case2DistinctSol a b c d cBar s C₁ C₂ x) x := by
  have hfun : case2DistinctSol a b c d cBar s C₁ C₂ = fun y : ℝ ↦
      C₁ • (Complex.exp (case2Eig1 a b c d cBar s * y) • case2Eigvec1 a b c d cBar s) +
        C₂ • (Complex.exp (case2Eig2 a b c d cBar s * y) • case2Eigvec2 a b c d cBar s) :=
    funext fun y ↦ case2DistinctSol_def a b c d cBar s C₁ C₂ y
  rw [hfun]; exact hasDerivAt_eig_comb x
    (charSystemMatrix_mulVec_case2Eigvec1 a b c d cBar x s hb hcBar)
    (charSystemMatrix_mulVec_case2Eigvec2 a b c d cBar x s hb hcBar)

/-- ODE representation and uniqueness on `[0, L]` in the distinct-eigenvalue regime (`b ≠ 0`). -/
theorem eq_case2DistinctSol_of_hasDerivWithinAt {a b c d cBar L : ℝ} {s : ℂ} (hL : 0 ≤ L)
    (hb : b ≠ 0) (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s ≠ 0)
    {What : ℝ → Fin 2 → ℂ} (hderiv : ∀ x ∈ Icc 0 L, HasDerivWithinAt What (charSystemMatrix
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ What x)
      (Icc 0 L) x) :
    ∃! p : ℂ × ℂ, ∀ x ∈ Icc 0 L, What x = case2DistinctSol a b c d cBar s p.1 p.2 x := by
  have hdet : case2Eigvec1 a b c d cBar s 0 * case2Eigvec2 a b c d cBar s 1 -
      case2Eigvec2 a b c d cBar s 0 * case2Eigvec1 a b c d cBar s 1 ≠ 0 := by
    simp only [case2Eigvec1_apply_zero, case2Eigvec2_apply_zero, one_mul]
    exact sub_ne_zero.mpr (case2Eigvec1_snd_ne_case2Eigvec2_snd a b c d cBar s hb hcBar hdisc).symm
  simpa only [case2DistinctSol_def] using eq_eig_comb_of_hasDerivWithinAt hL hcBar
    (fun x ↦ charSystemMatrix_mulVec_case2Eigvec1 a b c d cBar x s hb hcBar)
    (fun x ↦ charSystemMatrix_mulVec_case2Eigvec2 a b c d cBar x s hb hcBar) hdet hderiv

/-- Dual general solution for the Case 2 ODE in the distinct-eigenvalue regime when `c ≠ 0`. -/
noncomputable def case2DistinctSolAlt (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  C₁ • (Complex.exp (case2Eig1 a b c d cBar s * x) • case2EigvecAlt1 a b c d cBar s) +
    C₂ • (Complex.exp (case2Eig2 a b c d cBar s * x) • case2EigvecAlt2 a b c d cBar s)

/-- Definitional unfolding of `case2DistinctSolAlt`. -/
theorem case2DistinctSolAlt_def (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSolAlt a b c d cBar s C₁ C₂ x =
      C₁ • (Complex.exp (case2Eig1 a b c d cBar s * x) • case2EigvecAlt1 a b c d cBar s) +
        C₂ • (Complex.exp (case2Eig2 a b c d cBar s * x) •
          case2EigvecAlt2 a b c d cBar s) := by rfl

/-- Evaluation of `case2DistinctSolAlt` at `x = 0`. -/
@[simp] theorem case2DistinctSolAlt_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) :
    case2DistinctSolAlt a b c d cBar s C₁ C₂ 0 =
      C₁ • case2EigvecAlt1 a b c d cBar s + C₂ • case2EigvecAlt2 a b c d cBar s := by
  simp [case2DistinctSolAlt_def]

/-- First coordinate of `case2DistinctSolAlt`. -/
@[simp] theorem case2DistinctSolAlt_apply_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSolAlt a b c d cBar s C₁ C₂ x 0 =
      C₁ * Complex.exp (case2Eig1 a b c d cBar s * x) * case2EigvecAlt1 a b c d cBar s 0 +
        C₂ * Complex.exp (case2Eig2 a b c d cBar s * x) *
          case2EigvecAlt2 a b c d cBar s 0 := by simp [case2DistinctSolAlt_def, mul_assoc]

/-- Second coordinate of `case2DistinctSolAlt`. -/
@[simp] theorem case2DistinctSolAlt_apply_one (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2DistinctSolAlt a b c d cBar s C₁ C₂ x 1 =
      C₁ * Complex.exp (case2Eig1 a b c d cBar s * x) +
        C₂ * Complex.exp (case2Eig2 a b c d cBar s * x) := by simp [case2DistinctSolAlt_def]

/-- `case2DistinctSolAlt` satisfies the Case 2 ODE everywhere on `ℝ` (`c ≠ 0`, `cBar ≠ 0`). -/
theorem hasDerivAt_case2DistinctSolAlt (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) (hc : c ≠ 0)
    (hcBar : cBar ≠ 0) : HasDerivAt (case2DistinctSolAlt a b c d cBar s C₁ C₂) (charSystemMatrix
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        case2DistinctSolAlt a b c d cBar s C₁ C₂ x) x := by
  have hfun : case2DistinctSolAlt a b c d cBar s C₁ C₂ = fun y : ℝ ↦
      C₁ • (Complex.exp (case2Eig1 a b c d cBar s * y) • case2EigvecAlt1 a b c d cBar s) +
        C₂ • (Complex.exp (case2Eig2 a b c d cBar s * y) • case2EigvecAlt2 a b c d cBar s) :=
    funext fun y ↦ case2DistinctSolAlt_def a b c d cBar s C₁ C₂ y
  rw [hfun]; exact hasDerivAt_eig_comb x
    (charSystemMatrix_mulVec_case2EigvecAlt1 a b c d cBar x s hc hcBar)
    (charSystemMatrix_mulVec_case2EigvecAlt2 a b c d cBar x s hc hcBar)

/-- Dual ODE representation and uniqueness on `[0, L]` in the distinct regime (`c ≠ 0`). -/
theorem eq_case2DistinctSolAlt_of_hasDerivWithinAt {a b c d cBar L : ℝ} {s : ℂ} (hL : 0 ≤ L)
    (hc : c ≠ 0) (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s ≠ 0)
    {What : ℝ → Fin 2 → ℂ} (hderiv : ∀ x ∈ Icc 0 L, HasDerivWithinAt What (charSystemMatrix
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ What x)
      (Icc 0 L) x) :
    ∃! p : ℂ × ℂ, ∀ x ∈ Icc 0 L, What x = case2DistinctSolAlt a b c d cBar s p.1 p.2 x := by
  have hdet : case2EigvecAlt1 a b c d cBar s 0 * case2EigvecAlt2 a b c d cBar s 1 -
      case2EigvecAlt2 a b c d cBar s 0 * case2EigvecAlt1 a b c d cBar s 1 ≠ 0 := by
    simp only [case2EigvecAlt1_apply_one, case2EigvecAlt2_apply_one, mul_one]
    exact sub_ne_zero.mpr (case2EigvecAlt1_fst_ne_case2EigvecAlt2_fst a b c d cBar s hc hcBar hdisc)
  simpa only [case2DistinctSolAlt_def] using eq_eig_comb_of_hasDerivWithinAt hL hcBar
    (fun x ↦ charSystemMatrix_mulVec_case2EigvecAlt1 a b c d cBar x s hc hcBar)
    (fun x ↦ charSystemMatrix_mulVec_case2EigvecAlt2 a b c d cBar x s hc hcBar) hdet hderiv

/-- Boundary-condition matrix `A(s)` in the distinct-eigenvalue regime (`b ≠ 0`). -/
noncomputable def case2BCMatrix (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![
    ![-(R₀ : ℂ) + case2Eigvec1 a b c d cBar s 1, -(R₀ : ℂ) + case2Eigvec2 a b c d cBar s 1],
    ![Complex.exp (case2Eig1 a b c d cBar s * L) * (1 - R_L * case2Eigvec1 a b c d cBar s 1),
      Complex.exp (case2Eig2 a b c d cBar s * L) * (1 - R_L * case2Eigvec2 a b c d cBar s 1)]]

/-- Definitional unfolding of `case2BCMatrix`. -/
theorem case2BCMatrix_def (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    case2BCMatrix a b c d cBar L R₀ R_L s = Matrix.of ![
      ![-(R₀ : ℂ) + case2Eigvec1 a b c d cBar s 1, -(R₀ : ℂ) + case2Eigvec2 a b c d cBar s 1],
      ![Complex.exp (case2Eig1 a b c d cBar s * L) * (1 - R_L * case2Eigvec1 a b c d cBar s 1),
        Complex.exp (case2Eig2 a b c d cBar s * L) *
          (1 - R_L * case2Eigvec2 a b c d cBar s 1)]] := by rfl

/-- Determinant formula `\eqref{eqn: detA}` for `case2BCMatrix`. -/
theorem case2BCMatrix_det_eq (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    (case2BCMatrix a b c d cBar L R₀ R_L s).det =
      Complex.exp (case2Eig1 a b c d cBar s * L) *
          (-1 + (R_L : ℂ) * case2Eigvec1 a b c d cBar s 1) *
          (-(R₀ : ℂ) + case2Eigvec2 a b c d cBar s 1) +
        Complex.exp (case2Eig2 a b c d cBar s * L) *
          (1 - (R_L : ℂ) * case2Eigvec2 a b c d cBar s 1) *
          (-(R₀ : ℂ) + case2Eigvec1 a b c d cBar s 1) := by
  simp only [case2BCMatrix_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Reflective simplification `\eqref{eqn: root2}` when `R₀ = R_L = R ∈ {-1, 1}`. -/
theorem case2BCMatrix_det_refl_eq (a b c d cBar L R : ℝ) (hR : R = 1 ∨ R = -1) (s : ℂ) :
    (case2BCMatrix a b c d cBar L R R s).det =
      (Complex.exp (case2Eig1 a b c d cBar s * L) - Complex.exp (case2Eig2 a b c d cBar s * L)) *
        (-1 + (R : ℂ) * case2Eigvec1 a b c d cBar s 1) *
        (-(R : ℂ) + case2Eigvec2 a b c d cBar s 1) := by
  rw [case2BCMatrix_det_eq]; rcases hR with rfl | rfl <;> simp <;> ring

/-- Dual boundary-condition matrix `A_alt(s)` in the distinct-eigenvalue regime (`c ≠ 0`). -/
noncomputable def case2BCMatrixAlt (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![
    ![1 - (R₀ : ℂ) * case2EigvecAlt1 a b c d cBar s 0,
      1 - (R₀ : ℂ) * case2EigvecAlt2 a b c d cBar s 0],
    ![Complex.exp (case2Eig1 a b c d cBar s * L) * (case2EigvecAlt1 a b c d cBar s 0 - R_L),
      Complex.exp (case2Eig2 a b c d cBar s * L) * (case2EigvecAlt2 a b c d cBar s 0 - R_L)]]

/-- Definitional unfolding of `case2BCMatrixAlt`. -/
theorem case2BCMatrixAlt_def (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    case2BCMatrixAlt a b c d cBar L R₀ R_L s = Matrix.of ![
      ![1 - (R₀ : ℂ) * case2EigvecAlt1 a b c d cBar s 0,
        1 - (R₀ : ℂ) * case2EigvecAlt2 a b c d cBar s 0],
      ![Complex.exp (case2Eig1 a b c d cBar s * L) * (case2EigvecAlt1 a b c d cBar s 0 - R_L),
        Complex.exp (case2Eig2 a b c d cBar s * L) *
          (case2EigvecAlt2 a b c d cBar s 0 - R_L)]] := by rfl

/-- Reflective simplification of `(case2BCMatrixAlt ...).det` when `R₀ = R_L = R ∈ {-1, 1}`. -/
theorem case2BCMatrixAlt_det_refl_eq (a b c d cBar L R : ℝ) (hR : R = 1 ∨ R = -1) (s : ℂ) :
    (case2BCMatrixAlt a b c d cBar L R R s).det =
      (Complex.exp (case2Eig1 a b c d cBar s * L) - Complex.exp (case2Eig2 a b c d cBar s * L)) *
        (-case2EigvecAlt1 a b c d cBar s 0 + (R : ℂ)) *
        (1 - (R : ℂ) * case2EigvecAlt2 a b c d cBar s 0) := by
  simp only [case2BCMatrixAlt_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; rcases hR with rfl | rfl <;> simp <;> ring

/-- Real root `s₀ = (a + R * (b + c) + d) / 2` in Case 2 with `R₀ = R_L = R ∈ {-1, 1}`. -/
noncomputable def case2Eigenvalue0 (a b c d R : ℝ) : ℂ := ((a + R * (b + c) + d : ℝ) : ℂ) / 2

/-- Definitional unfolding of `case2Eigenvalue0`. -/
theorem case2Eigenvalue0_def (a b c d R : ℝ) :
    case2Eigenvalue0 a b c d R = ((a + R * (b + c) + d : ℝ) : ℂ) / 2 := by rfl

/-- `case2Eigenvalue0` has zero imaginary part. -/
theorem im_case2Eigenvalue0_eq_zero (a b c d R : ℝ) : (case2Eigenvalue0 a b c d R).im = 0 := by
  simp [case2Eigenvalue0_def]

/-- Factorization of `(-1 + R * v₁⁽²⁾) * (-R + v₂⁽²⁾)` into `2 * (s₀ - s) / b` (`R ∈ {-1, 1}`).
-/
theorem case2Eigvec_refl_factor_eq (a b c d cBar R : ℝ) (hb : b ≠ 0) (hcBar : cBar ≠ 0)
    (hR : R = 1 ∨ R = -1) (s : ℂ) : (-1 + (R : ℂ) * case2Eigvec1 a b c d cBar s 1) *
      (-(R : ℂ) + case2Eigvec2 a b c d cBar s 1) = 2 * (case2Eigenvalue0 a b c d R - s) / b := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  obtain ⟨hsum', hmul'⟩ := case2Eig_vieta a b c d cBar hcBar s
  let v1 := case2Eigvec1 a b c d cBar s 1; let v2 := case2Eigvec2 a b c d cBar s 1
  have hv_sum : v1 + v2 = (2 * s - a - d) / b := by
    simp only [v1, v2, case2Eigvec1_apply_one, case2Eigvec2_apply_one]
    field_simp [hbC]; linear_combination -hsum'
  have hv_prod : v1 * v2 = (c : ℂ) / b := by
    simp only [v1, v2, case2Eigvec1_apply_one, case2Eigvec2_apply_one]
    field_simp [hbC]; linear_combination ((a : ℂ) - s) * hsum' + hmul'
  have hfact : (-1 + (R : ℂ) * v1) * (-(R : ℂ) + v2) = (R : ℂ) - (v1 + v2) + R * (v1 * v2) := by
    rcases hR with rfl | rfl <;> simp <;> ring
  change (-1 + (R : ℂ) * v1) * (-(R : ℂ) + v2) = _
  rw [hfact, hv_sum, hv_prod, case2Eigenvalue0_def]; push_cast; field_simp [hbC]; ring

/-- Dual factorization of `(-v₁_alt⁽¹⁾ + R) * (1 - R * v₂_alt⁽¹⁾)` into `2 * (s₀ - s) / c`. -/
theorem case2EigvecAlt_refl_factor_eq (a b c d cBar R : ℝ) (hc : c ≠ 0) (hcBar : cBar ≠ 0)
    (hR : R = 1 ∨ R = -1) (s : ℂ) : (-case2EigvecAlt1 a b c d cBar s 0 + (R : ℂ)) *
      (1 - (R : ℂ) * case2EigvecAlt2 a b c d cBar s 0) =
      2 * (case2Eigenvalue0 a b c d R - s) / c := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  obtain ⟨hsum', hmul'⟩ := case2Eig_vieta a b c d cBar hcBar s
  let u1 := case2EigvecAlt1 a b c d cBar s 0; let u2 := case2EigvecAlt2 a b c d cBar s 0
  have hu_sum : u1 + u2 = (2 * s - a - d) / c := by
    simp only [u1, u2, case2EigvecAlt1_apply_zero, case2EigvecAlt2_apply_zero]
    field_simp [hcC]; linear_combination hsum'
  have hu_prod : u1 * u2 = (b : ℂ) / c := by
    simp only [u1, u2, case2EigvecAlt1_apply_zero, case2EigvecAlt2_apply_zero]
    field_simp [hcC]; linear_combination hmul' - ((d : ℂ) - s) * hsum'
  have hfact : (-u1 + (R : ℂ)) * (1 - (R : ℂ) * u2) = (R : ℂ) - (u1 + u2) + R * (u1 * u2) := by
    rcases hR with rfl | rfl <;> simp <;> ring
  change (-u1 + (R : ℂ)) * (1 - (R : ℂ) * u2) = _
  rw [hfact, hu_sum, hu_prod, case2Eigenvalue0_def]; push_cast; field_simp [hcC]; ring

/-- Positive-branch eigenvalues `s_n^+` for `1 ≤ n` in Case 2 with `R₀ = R_L = R ∈ {-1, 1}`. -/
noncomputable def case2EigenvaluePlus (a b c d cBar L : ℝ) (n : ℕ) : ℂ := ((a + d : ℝ) : ℂ) / 2 +
  Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `case2EigenvaluePlus`. -/
theorem case2EigenvaluePlus_def (a b c d cBar L : ℝ) (n : ℕ) :
    case2EigenvaluePlus a b c d cBar L n = ((a + d : ℝ) : ℂ) / 2 +
      Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Negative-branch eigenvalues `s_n^-` for `1 ≤ n` in Case 2 with `R₀ = R_L = R ∈ {-1, 1}`. -/
noncomputable def case2EigenvalueMinus (a b c d cBar L : ℝ) (n : ℕ) : ℂ := ((a + d : ℝ) : ℂ) / 2 -
  Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `case2EigenvalueMinus`. -/
theorem case2EigenvalueMinus_def (a b c d cBar L : ℝ) (n : ℕ) :
    case2EigenvalueMinus a b c d cBar L n = ((a + d : ℝ) : ℂ) / 2 -
      Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) := by
  rfl

private lemma case2Branch_sub_sq {a b c d cBar L : ℝ} {n : ℕ} {s : ℂ}
    (hs : s = case2EigenvaluePlus a b c d cBar L n ∨ s = case2EigenvalueMinus a b c d cBar L n) :
    (s - ((a : ℂ) + d) / 2) ^ 2 =
      (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) := by
  rcases hs with rfl | rfl
  · simp only [case2EigenvaluePlus_def, Complex.ofReal_add]
    rw [show ((a : ℂ) + d) / 2 +
        Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) -
        ((a : ℂ) + d) / 2 =
      Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) from
      by ring, Complex.sq_sqrt]
  · simp only [case2EigenvalueMinus_def, Complex.ofReal_add]
    rw [show ((a : ℂ) + d) / 2 -
        Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) -
        ((a : ℂ) + d) / 2 =
      -Complex.sqrt (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) from
      by ring, neg_sq, Complex.sq_sqrt]

private lemma case2Disc_ne_zero_of_branch {a b c d cBar L : ℝ} {n : ℕ} {s : ℂ} (hL : 0 < L)
    (hcBar : cBar ≠ 0) (hn : 1 ≤ n) (hs : s = case2EigenvaluePlus a b c d cBar L n ∨
      s = case2EigenvalueMinus a b c d cBar L n) : case2Disc a b c d cBar s ≠ 0 := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [case2Disc_eq _ _ _ _ _ hcBar, case2Branch_sub_sq hs]
  have hval : 4 * ((((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ)) -
      (b : ℂ) * c) / (cBar : ℂ) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / L ^ 2 := by
    push_cast; field_simp [hc, hL_ne]; ring
  rw [hval]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (pow_ne_zero 2 hn_ne))
    (pow_ne_zero 2 hL_ne)

/-- Any root `s_n^+` with `1 ≤ n` (`0 < L`, `cBar ≠ 0`) lies in the distinct-eigenvalue regime. -/
theorem case2Disc_case2EigenvaluePlus_ne_zero {a b c d cBar L : ℝ} {n : ℕ}
    (hL : 0 < L) (hcBar : cBar ≠ 0) (hn : 1 ≤ n) :
    case2Disc a b c d cBar (case2EigenvaluePlus a b c d cBar L n) ≠ 0 :=
  case2Disc_ne_zero_of_branch hL hcBar hn (Or.inl rfl)

/-- Any root `s_n^-` with `1 ≤ n` (`0 < L`, `cBar ≠ 0`) lies in the distinct-eigenvalue regime. -/
theorem case2Disc_case2EigenvalueMinus_ne_zero {a b c d cBar L : ℝ} {n : ℕ}
    (hL : 0 < L) (hcBar : cBar ≠ 0) (hn : 1 ≤ n) :
    case2Disc a b c d cBar (case2EigenvalueMinus a b c d cBar L n) ≠ 0 :=
  case2Disc_ne_zero_of_branch hL hcBar hn (Or.inr rfl)

/-- Characterization of `\eqref{eqn: hard}`, `exp(λ₁(s) L) = exp(λ₂(s) L)`, in the
distinct-eigenvalue regime (`case2Disc ≠ 0`, `0 < L`, `cBar ≠ 0`). -/
theorem exp_case2Eig1_eq_exp_case2Eig2_iff (a b c d cBar L : ℝ)
    (hL : 0 < L) (hcBar : cBar ≠ 0) {s : ℂ} (hdisc : case2Disc a b c d cBar s ≠ 0) :
    Complex.exp (case2Eig1 a b c d cBar s * L) = Complex.exp (case2Eig2 a b c d cBar s * L) ↔
      ∃ n : ℕ, 1 ≤ n ∧ (s = case2EigenvaluePlus a b c d cBar L n ∨
        s = case2EigenvalueMinus a b c d cBar L n) := by
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc_ne : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have hdiff : (case2Eig1 a b c d cBar s - case2Eig2 a b c d cBar s) * L =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hk
    have hk_ne : k ≠ 0 := by
      rintro rfl; simp only [Int.cast_zero, zero_mul, mul_eq_zero, hL_ne, or_false] at hdiff
      have hsq := congrArg (· ^ 2) hdiff
      rw [case2Eig1_sub_case2Eig2_sq, zero_pow (by norm_num)] at hsq; exact hdisc hsq
    have hsq : case2Disc a b c d cBar s * (L : ℂ) ^ 2 =
        -((k : ℂ) ^ 2 * 4 * (Real.pi : ℂ) ^ 2) := by
      rw [← case2Eig1_sub_case2Eig2_sq, ← mul_pow, hdiff, mul_pow, mul_pow, mul_pow, Complex.I_sq]
      ring
    let n : ℕ := k.natAbs
    have hn : 1 ≤ n := Int.natAbs_pos.mpr hk_ne
    have hkn : (k : ℂ) ^ 2 = (n : ℂ) ^ 2 := by exact_mod_cast (by simp [n] : (k : ℤ) ^ 2 = n ^ 2)
    rw [hkn, case2Disc_eq _ _ _ _ _ hcBar] at hsq
    have hquad : (s - ((a : ℂ) + d) / 2) ^ 2 = (Complex.sqrt
        (((b * c - Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 : ℝ) : ℂ))) ^ 2 := by
      rw [Complex.sq_sqrt]
      have hsq' : 4 * ((s - ((a : ℂ) + d) / 2) ^ 2 - (b : ℂ) * c) * (L : ℂ) ^ 2 =
          -((n : ℂ) ^ 2 * 4 * (Real.pi : ℂ) ^ 2) * (cBar : ℂ) ^ 2 := by
        have hm := congrArg (· * (cBar : ℂ) ^ 2) hsq
        field_simp [hc_ne] at hm; linear_combination hm
      push_cast; field_simp [hL_ne]; linear_combination hsq'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hplus | hminus
    · refine ⟨n, hn, Or.inl ?_⟩
      simp only [case2EigenvaluePlus_def, Complex.ofReal_add]; linear_combination hplus
    · refine ⟨n, hn, Or.inr ?_⟩
      simp only [case2EigenvalueMinus_def, Complex.ofReal_add]; linear_combination hminus
  · rintro ⟨n, _, hs⟩
    have hquad : (s - ((a : ℂ) + d) / 2) ^ 2 - (b : ℂ) * c =
        -((Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (cBar : ℂ) ^ 2 / (L : ℂ) ^ 2) := by
      rw [case2Branch_sub_sq hs]; push_cast; ring
    have hsq : ((case2Eig1 a b c d cBar s - case2Eig2 a b c d cBar s) * L) ^ 2 =
        ((n : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 := by
      rw [mul_pow, case2Eig1_sub_case2Eig2_sq, case2Disc_eq _ _ _ _ _ hcBar, hquad,
        mul_pow, mul_pow, mul_pow, Complex.I_sq]
      field_simp [hc_ne, hL_ne]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
    · exact ⟨(n : ℤ), by push_cast; linear_combination hp⟩
    · exact ⟨-(n : ℤ), by push_cast; linear_combination hm⟩

private lemma im_sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ).sqrt).im = 0 := by
  rw [Complex.sqrt_eq_real_add_ite]; simp [Complex.norm_real, abs_of_nonneg hr]

/-- When `b * c ≥ π ^ 2 * n ^ 2 * cBar ^ 2 / L ^ 2`, `case2EigenvaluePlus` is purely real. -/
theorem im_case2EigenvaluePlus_eq_zero (a b c d cBar L : ℝ) (n : ℕ)
    (hnonneg : Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 ≤ b * c) :
    (case2EigenvaluePlus a b c d cBar L n).im = 0 := by
  rw [case2EigenvaluePlus_def, Complex.add_im, im_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hnonneg)]
  simp

/-- When `b * c ≥ π ^ 2 * n ^ 2 * cBar ^ 2 / L ^ 2`, `case2EigenvalueMinus` is purely real. -/
theorem im_case2EigenvalueMinus_eq_zero (a b c d cBar L : ℝ) (n : ℕ)
    (hnonneg : Real.pi ^ 2 * (n : ℝ) ^ 2 * cBar ^ 2 / L ^ 2 ≤ b * c) :
    (case2EigenvalueMinus a b c d cBar L n).im = 0 := by
  rw [case2EigenvalueMinus_def, Complex.sub_im, im_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hnonneg)]
  simp

end DistinctEigenvalues

/-! ### 3. Repeated-Eigenvalue Regime -/

section RepeatedEigenvalue

/-- Repeated eigenvalue `λ = -(a - d) / (2 * cBar)` when `case2Disc = 0`. -/
noncomputable def case2RepeatedEig (a d cBar : ℝ) : ℂ := -((a - d : ℝ) : ℂ) / (2 * (cBar : ℂ))

/-- Definitional unfolding of `case2RepeatedEig`. -/
theorem case2RepeatedEig_def (a d cBar : ℝ) :
    case2RepeatedEig a d cBar = -((a - d : ℝ) : ℂ) / (2 * (cBar : ℂ)) := by rfl

/-- When `case2Disc = 0`, `case2Eig1` reduces to `case2RepeatedEig`. -/
theorem case2Eig1_eq_case2RepeatedEig (a b c d cBar : ℝ) {s : ℂ}
    (hdisc : case2Disc a b c d cBar s = 0) :
    case2Eig1 a b c d cBar s = case2RepeatedEig a d cBar := by
  simp only [case2Eig1_def, case2RepeatedEig_def, hdisc, Complex.sqrt_zero, zero_div, add_zero]
  push_cast; ring

/-- When `case2Disc = 0`, `case2Eig2` reduces to `case2RepeatedEig`. -/
theorem case2Eig2_eq_case2RepeatedEig (a b c d cBar : ℝ) {s : ℂ}
    (hdisc : case2Disc a b c d cBar s = 0) :
    case2Eig2 a b c d cBar s = case2RepeatedEig a d cBar := by
  simp only [case2Eig2_def, case2RepeatedEig_def, hdisc, Complex.sqrt_zero, zero_div, sub_zero]
  push_cast; ring

/-- Nilpotency `(M - λ • 1) ^ 2 = 0` in the repeated-eigenvalue regime `case2Disc = 0`. -/
theorem charSystemMatrix_sub_repeatedEig_sq_eq_zero (a b c d cBar x : ℝ) {s : ℂ}
    (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s = 0) :
    (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s -
      case2RepeatedEig a d cBar • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hsq : (s - ((a : ℂ) + d) / 2) ^ 2 = (b : ℂ) * c :=
    (case2Disc_eq_zero_iff a b c d cBar hcBar s).mp hdisc
  have h4 : (2 * s - (a : ℂ) - d) ^ 2 - 4 * (b : ℂ) * c = 0 := by linear_combination 4 * hsq
  rw [sq, ← Matrix.ext_iff, Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      charSystemMatrix_apply, case2RepeatedEig_def, smul_eq_mul, Fin.sum_univ_two,
      Matrix.zero_apply] <;> push_cast <;> field_simp [hc]
  · linear_combination h4
  · ring
  · ring
  · linear_combination h4

/-- General solution in the repeated-eigenvalue regime `case2Disc = 0`. -/
noncomputable def case2RepeatedSol (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  C₁ • (Complex.exp (case2RepeatedEig a d cBar * x) •
    ((1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)) *ᵥ ![1, 0])) +
  C₂ • (Complex.exp (case2RepeatedEig a d cBar * x) •
    ((1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)) *ᵥ ![0, 1]))

/-- Definitional unfolding of `case2RepeatedSol`. -/
theorem case2RepeatedSol_def (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2RepeatedSol a b c d cBar s C₁ C₂ x =
      C₁ • (Complex.exp (case2RepeatedEig a d cBar * x) •
        ((1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
          (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)) *ᵥ ![1, 0])) +
      C₂ • (Complex.exp (case2RepeatedEig a d cBar * x) •
        ((1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
          (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)) *ᵥ ![0, 1])) := by rfl

/-- Compact matrix-vector form of `case2RepeatedSol`. -/
theorem case2RepeatedSol_eq_exp_smul (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2RepeatedSol a b c d cBar s C₁ C₂ x = Complex.exp (case2RepeatedEig a d cBar * x) •
      ((1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
        (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)) *ᵥ ![C₁, C₂]) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1 + (x : ℂ) • (charSystemMatrix (fun _ ↦ a)
    (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) 0 s - case2RepeatedEig a d cBar • 1)
  have hv : ![C₁, C₂] = C₁ • ![1, 0] + C₂ • ![0, 1] := by
    rw [funext_iff, Fin.forall_fin_two]; simp
  rw [case2RepeatedSol_def]
  change C₁ • (Complex.exp (case2RepeatedEig a d cBar * x) • (A *ᵥ ![1, 0])) +
      C₂ • (Complex.exp (case2RepeatedEig a d cBar * x) • (A *ᵥ ![0, 1])) =
    Complex.exp (case2RepeatedEig a d cBar * x) • (A *ᵥ ![C₁, C₂])
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]; simp [mul_comm]

/-- First coordinate of `case2RepeatedSol`. -/
@[simp] theorem case2RepeatedSol_apply_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2RepeatedSol a b c d cBar s C₁ C₂ x 0 = Complex.exp (case2RepeatedEig a d cBar * x) *
      (C₁ * (1 + (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2)) + C₂ * (-(b : ℂ) * x / cBar)) := by
  rw [case2RepeatedSol_eq_exp_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.sub_apply,
    charSystemMatrix_apply, case2RepeatedEig_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, zero_add]
  congr 1; by_cases hc : (cBar : ℂ) = 0 <;> [simp [hc]; (push_cast; field_simp [hc]; ring)]

/-- Second coordinate of `case2RepeatedSol`. -/
@[simp] theorem case2RepeatedSol_apply_one (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case2RepeatedSol a b c d cBar s C₁ C₂ x 1 = Complex.exp (case2RepeatedEig a d cBar * x) *
      (C₁ * ((c : ℂ) * x / cBar) + C₂ * (1 - (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2))) := by
  rw [case2RepeatedSol_eq_exp_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.smul_apply, Matrix.sub_apply, charSystemMatrix_apply, case2RepeatedEig_def,
    Matrix.one_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  congr 1; by_cases hc : (cBar : ℂ) = 0 <;> [simp [hc]; (push_cast; field_simp [hc]; ring)]

/-- Evaluation of `case2RepeatedSol` at `x = 0`. -/
@[simp] theorem case2RepeatedSol_zero (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) :
    case2RepeatedSol a b c d cBar s C₁ C₂ 0 = ![C₁, C₂] := by
  rw [funext_iff, Fin.forall_fin_two]; simp

/-- `case2RepeatedSol` satisfies the Case 2 spatial ODE everywhere on `ℝ` (`case2Disc = 0`). -/
theorem hasDerivAt_case2RepeatedSol (a b c d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ)
    (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s = 0) :
    HasDerivAt (case2RepeatedSol a b c d cBar s C₁ C₂)
      (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        case2RepeatedSol a b c d cBar s C₁ C₂ x) x := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  have hsq : (s - ((a : ℂ) + d) / 2) ^ 2 = (b : ℂ) * c :=
    (case2Disc_eq_zero_iff a b c d cBar hcBar s).mp hdisc
  have h4 : (2 * s - (a : ℂ) - d) ^ 2 - 4 * (b : ℂ) * c = 0 := by linear_combination 4 * hsq
  let lam := case2RepeatedEig a d cBar
  let q₀ := C₁ / cBar * (s - ((a : ℂ) + d) / 2) - C₂ * b / cBar
  let q₁ := C₁ * c / cBar - C₂ / cBar * (s - ((a : ℂ) + d) / 2)
  rw [hasDerivAt_pi, Fin.forall_fin_two]; constructor
  · have hfun : (fun y : ℝ ↦ case2RepeatedSol a b c d cBar s C₁ C₂ y 0) =
        fun y : ℝ ↦ Complex.exp (lam * y) * (C₁ + q₀ * y) := by
      funext y; simp only [case2RepeatedSol_apply_zero, lam, q₀]; ring
    have hcoeff : lam * (C₁ + q₀ * x) + q₀ = -((a : ℂ) - s) / cBar *
        (C₁ * (1 + (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2)) + C₂ * (-(b : ℂ) * x / cBar)) +
        -(b : ℂ) / cBar * (C₁ * ((c : ℂ) * x / cBar) +
          C₂ * (1 - (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2))) := by
      simp only [lam, case2RepeatedEig_def, q₀]; push_cast; field_simp [hc]
      linear_combination -(C₁ * x) * h4
    rw [hfun]; refine (hasDerivAt_cexp_mul_affine lam C₁ q₀ x).congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, charSystemMatrix_apply,
      case2RepeatedSol_apply_zero, case2RepeatedSol_apply_one]; rw [hcoeff]; ring
  · have hfun : (fun y : ℝ ↦ case2RepeatedSol a b c d cBar s C₁ C₂ y 1) =
        fun y : ℝ ↦ Complex.exp (lam * y) * (C₂ + q₁ * y) := by
      funext y; simp only [case2RepeatedSol_apply_one, lam, q₁]; ring
    have hcoeff : lam * (C₂ + q₁ * x) + q₁ = (c : ℂ) / cBar *
        (C₁ * (1 + (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2)) + C₂ * (-(b : ℂ) * x / cBar)) +
        ((d : ℂ) - s) / cBar * (C₁ * ((c : ℂ) * x / cBar) +
          C₂ * (1 - (x : ℂ) / cBar * (s - ((a : ℂ) + d) / 2))) := by
      simp only [lam, case2RepeatedEig_def, q₁]; push_cast; field_simp [hc]
      linear_combination -(C₂ * x) * h4
    rw [hfun]; refine (hasDerivAt_cexp_mul_affine lam C₂ q₁ x).congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, charSystemMatrix_apply,
      case2RepeatedSol_apply_zero, case2RepeatedSol_apply_one]; rw [hcoeff]; ring

/-- ODE representation and uniqueness on `[0, L]` in the repeated-eigenvalue regime. -/
theorem eq_case2RepeatedSol_of_hasDerivWithinAt {a b c d cBar L : ℝ} {s : ℂ} (hL : 0 ≤ L)
    (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s = 0) {What : ℝ → Fin 2 → ℂ}
    (hderiv : ∀ x ∈ Icc 0 L, HasDerivWithinAt What (charSystemMatrix (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ What x) (Icc 0 L) x) :
    ∀ x ∈ Icc 0 L, What x = case2RepeatedSol a b c d cBar s (What 0 0) (What 0 1) x := by
  have hinit : What 0 = case2RepeatedSol a b c d cBar s (What 0 0) (What 0 1) 0 := by
    rw [funext_iff, Fin.forall_fin_two]; simp
  exact eq_of_hasDerivWithinAt_charSystemMatrix continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ hcBar)
    hderiv (fun x _ ↦ (hasDerivAt_case2RepeatedSol a b c d cBar s (What 0 0) (What 0 1) x
      hcBar hdisc).hasDerivWithinAt) (left_mem_Icc.mpr hL) hinit

/-- Boundary-condition matrix `A(s)` in the repeated-eigenvalue regime `case2Disc = 0`. -/
noncomputable def case2RepeatedBCMatrix (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![
    ![-(R₀ : ℂ), 1],
    ![Complex.exp (case2RepeatedEig a d cBar * L) *
        (1 + (L : ℂ) / cBar * (s - ((a + d : ℝ) : ℂ) / 2) - R_L * ((c : ℂ) * L / cBar)),
      Complex.exp (case2RepeatedEig a d cBar * L) *
        (-(b : ℂ) * L / cBar - R_L * (1 - (L : ℂ) / cBar * (s - ((a + d : ℝ) : ℂ) / 2)))]]

/-- Definitional unfolding of `case2RepeatedBCMatrix`. -/
theorem case2RepeatedBCMatrix_def (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    case2RepeatedBCMatrix a b c d cBar L R₀ R_L s = Matrix.of ![
      ![-(R₀ : ℂ), 1],
      ![Complex.exp (case2RepeatedEig a d cBar * L) *
          (1 + (L : ℂ) / cBar * (s - ((a + d : ℝ) : ℂ) / 2) - R_L * ((c : ℂ) * L / cBar)),
        Complex.exp (case2RepeatedEig a d cBar * L) * (-(b : ℂ) * L / cBar -
          R_L * (1 - (L : ℂ) / cBar * (s - ((a + d : ℝ) : ℂ) / 2)))]] := by rfl

/-- Determinant formula `\eqref{eqn: detA_case2}` for `case2RepeatedBCMatrix`. -/
theorem case2RepeatedBCMatrix_det_eq (a b c d cBar L R₀ R_L : ℝ) (s : ℂ) :
    (case2RepeatedBCMatrix a b c d cBar L R₀ R_L s).det =
      Complex.exp (case2RepeatedEig a d cBar * L) *
        (-(R₀ : ℂ) * (-(b : ℂ) * L / cBar -
            (R_L : ℂ) * (1 + (L : ℂ) / cBar * (((a + d : ℝ) : ℂ) / 2 - s))) -
          (1 + (L : ℂ) / cBar * (s - ((a + d : ℝ) : ℂ) / 2) -
            (R_L : ℂ) * ((c : ℂ) * L / cBar))) := by
  simp only [case2RepeatedBCMatrix_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Reflective simplification `\eqref{eqn: case2root}` when `R₀ = R_L = R ∈ {-1, 1}`. -/
theorem case2RepeatedBCMatrix_det_refl_eq (a b c d cBar L R : ℝ) (hR : R = 1 ∨ R = -1) (s : ℂ) :
    (case2RepeatedBCMatrix a b c d cBar L R R s).det =
      Complex.exp (case2RepeatedEig a d cBar * L) *
        ((R : ℂ) * ((L : ℂ) / cBar) * ((b : ℂ) + c) +
          ((L : ℂ) / cBar) * ((a : ℂ) + d - 2 * s)) := by
  rw [case2RepeatedBCMatrix_det_eq]; push_cast; rcases hR with rfl | rfl <;> simp <;> ring

end RepeatedEigenvalue

/-! ### 4. Complete Bidirectional Case 2 Spectrum (`R₀ = R_L = R ∈ {-1, 1}`) -/

section ReflectiveSpectrum

/-- For `R₀ = R_L = R ∈ {-1, 1}`, `case2Eigenvalue0` yields an explicit Case 2 continuous
eigenmode for all `a, b, c, d` (both `b = c` and `b ≠ c`, including `b = 0, c ≠ 0`). -/
theorem isContinuousEigenmode_case2Eigenvalue0 (a b c d cBar L R₀ R_L : ℝ)
    (hL : 0 < L) (hcBar : cBar ≠ 0) (hEq : R₀ = R_L) (hR : R₀ = 1 ∨ R₀ = -1) :
    ∃ What, IsContinuousEigenmode (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ d) (fun _ ↦ cBar) L R₀ R_L (case2Eigenvalue0 a b c d R₀) What := by
  have hc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  let mu : ℂ := (-(a : ℂ) - R₀ * b + R₀ * c + d) / (2 * cBar)
  let What : ℝ → Fin 2 → ℂ := fun x ↦ Complex.exp (mu * x) • ![1, (R₀ : ℂ)]
  refine ⟨What, isContinuousEigenmode_iff.mpr ⟨⟨0, left_mem_Icc.mpr hL.le, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro h0
    have h00 : (1 : ℂ) = 0 := by simpa [What] using congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
    exact one_ne_zero h00
  · intro x _
    refine ((hasDerivAt_cexp_const_mul mu x).smul_const ![1, (R₀ : ℂ)]
      ).hasDerivWithinAt.congr_deriv ?_
    rw [funext_iff, Fin.forall_fin_two]
    constructor <;> simp only [What, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        charSystemMatrix_apply, case2Eigenvalue0_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mu] <;>
      rcases hR with rfl | rfl <;> push_cast <;> field_simp [hc] <;> ring
  · simp [What]
  · subst hEq; simp only [What, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; rcases hR with rfl | rfl <;> simp

private lemma case2_refl_forward_det_zero {L R₀ : ℝ} {lam₁ lam₂ C₁ C₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} {What : ℝ → Fin 2 → ℂ} (hL : 0 < L)
    (hne : ∃ x ∈ Icc 0 L, What x ≠ 0)
    (hsol : ∀ x ∈ Icc 0 L,
      What x = C₁ • (Complex.exp (lam₁ * x) • v₁) + C₂ • (Complex.exp (lam₂ * x) • v₂))
    (hbc0 : What 0 1 = (R₀ : ℂ) * What 0 0) (hbcL : What L 0 = (R₀ : ℂ) * What L 1) :
    (-(R₀ : ℂ) * v₁ 0 + v₁ 1) * (Complex.exp (lam₂ * L) * (v₂ 0 - (R₀ : ℂ) * v₂ 1)) -
      (-(R₀ : ℂ) * v₂ 0 + v₂ 1) * (Complex.exp (lam₁ * L) * (v₁ 0 - (R₀ : ℂ) * v₁ 1)) = 0 := by
  rcases hne with ⟨x₀, hx₀, hx₀_ne⟩
  have hC_ne : ![C₁, C₂] ≠ 0 := by
    intro h0
    have hC1 : C₁ = 0 := by simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
    have hC2 : C₂ = 0 := by simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 1) h0
    apply hx₀_ne; rw [hsol x₀ hx₀, hC1, hC2]; simp
  have hmat : Matrix.of ![
      ![-(R₀ : ℂ) * v₁ 0 + v₁ 1, -(R₀ : ℂ) * v₂ 0 + v₂ 1],
      ![Complex.exp (lam₁ * L) * (v₁ 0 - (R₀ : ℂ) * v₁ 1),
        Complex.exp (lam₂ * L) * (v₂ 0 - (R₀ : ℂ) * v₂ 1)]] *ᵥ ![C₁, C₂] = 0 := by
    have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) (hsol 0 (left_mem_Icc.mpr hL.le))
    have h01 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) (hsol 0 (left_mem_Icc.mpr hL.le))
    have hL0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) (hsol L (right_mem_Icc.mpr hL.le))
    have hL1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) (hsol L (right_mem_Icc.mpr hL.le))
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h00 h01
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hL0 hL1
    rw [funext_iff, Fin.forall_fin_two]
    constructor <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    · linear_combination -h01 + (R₀ : ℂ) * h00 + hbc0
    · linear_combination -hL0 + (R₀ : ℂ) * hL1 + hbcL
  simpa [Matrix.det_fin_two] using Matrix.exists_mulVec_eq_zero_iff.mp ⟨![C₁, C₂], hC_ne, hmat⟩

private lemma case2_refl_distinct_solve {a b c d cBar L R₀ w : ℝ} {s : ℂ}
    (hL : 0 < L) (hw : w ≠ 0) (hcBar : cBar ≠ 0) (hdisc : case2Disc a b c d cBar s ≠ 0)
    (hdet0 : (Complex.exp (case2Eig1 a b c d cBar s * L) -
        Complex.exp (case2Eig2 a b c d cBar s * L)) *
      (2 * (case2Eigenvalue0 a b c d R₀ - s) / w) = 0) :
    s = case2Eigenvalue0 a b c d R₀ ∨ ∃ n : ℕ, 1 ≤ n ∧
      (s = case2EigenvaluePlus a b c d cBar L n ∨ s = case2EigenvalueMinus a b c d cBar L n) := by
  rcases mul_eq_zero.mp hdet0 with hexp | hfac
  · exact Or.inr ((exp_case2Eig1_eq_exp_case2Eig2_iff a b c d cBar L hL hcBar hdisc).mp
      (sub_eq_zero.mp hexp))
  · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hfac).resolve_right
        (Complex.ofReal_ne_zero.mpr hw)) with h2 | hs0
    · exact False.elim (two_ne_zero h2)
    · exact Or.inl (sub_eq_zero.mp hs0).symm

private lemma case2_refl_distinct_mode {a b c d cBar L R₀ R_L : ℝ} {s lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (C₁ C₂ : ℂ) (hL : 0 < L) (hEq : R₀ = R_L)
    (hv₁ : ∀ x, charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ v₁ = lam₁ • v₁)
    (hv₂ : ∀ x, charSystemMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) x s *ᵥ v₂ = lam₂ • v₂)
    (hexp : Complex.exp (lam₁ * L) = Complex.exp (lam₂ * L))
    (hne0 : C₁ • v₁ + C₂ • v₂ ≠ 0)
    (hbc0 : C₁ * v₁ 1 + C₂ * v₂ 1 = (R₀ : ℂ) * (C₁ * v₁ 0 + C₂ * v₂ 0))
    (hbcL : C₁ * v₁ 0 + C₂ * v₂ 0 = (R₀ : ℂ) * (C₁ * v₁ 1 + C₂ * v₂ 1)) :
    ∃ What, IsContinuousEigenmode (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ cBar) L R₀ R_L s What := by
  let What : ℝ → Fin 2 → ℂ := fun y ↦ C₁ • (Complex.exp (lam₁ * y) • v₁) +
    C₂ • (Complex.exp (lam₂ * y) • v₂)
  refine ⟨What, isContinuousEigenmode_iff.mpr ⟨⟨0, left_mem_Icc.mpr hL.le, ?_⟩, ?_, ?_, ?_⟩⟩
  · simpa [What] using hne0
  · exact fun x _ ↦ (hasDerivAt_eig_comb x (hv₁ x) (hv₂ x)).hasDerivWithinAt
  · simpa [What, mul_assoc] using hbc0
  · subst hEq; simp only [What, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp]
    linear_combination Complex.exp (lam₂ * L) * hbcL

/-- Complete bidirectional characterization of Case 2 continuous eigenmodes for reflective
boundary conditions `R₀ = R_L ∈ {-1, 1}` (`0 < L`, `cBar ≠ 0`, `b ≠ 0 ∨ c ≠ 0`), covering both
the distinct-eigenvalue and repeated-eigenvalue regimes as well as `b = 0, c ≠ 0`. -/
theorem isContinuousEigenmode_case2_refl_iff (a b c d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0) (hEq : R₀ = R_L) (hR : R₀ = 1 ∨ R₀ = -1)
    (s : ℂ) : (∃ What, IsContinuousEigenmode (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
        (fun _ ↦ cBar) L R₀ R_L s What) ↔
      s = case2Eigenvalue0 a b c d R₀ ∨ ∃ n : ℕ, 1 ≤ n ∧
        (s = case2EigenvaluePlus a b c d cBar L n ∨ s = case2EigenvalueMinus a b c d cBar L n) := by
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc_ne : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  constructor
  · rintro ⟨What, hmode⟩
    rw [isContinuousEigenmode_iff] at hmode
    rcases hmode with ⟨⟨x₀, hx₀, hne⟩, hderiv, hbc0, hbcL⟩
    subst hEq
    by_cases hdisc : case2Disc a b c d cBar s = 0
    · have hsol := eq_case2RepeatedSol_of_hasDerivWithinAt hL.le hcBar hdisc hderiv
      have h0_ne : ![What 0 0, What 0 1] ≠ 0 := by
        intro h0
        have hw0 : What 0 0 = 0 := by simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
        have hw1 : What 0 1 = 0 := by simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 1) h0
        apply hne; rw [hsol x₀ hx₀]; simp [case2RepeatedSol_def, hw0, hw1]
      have hmat : case2RepeatedBCMatrix a b c d cBar L R₀ R₀ s *ᵥ ![What 0 0, What 0 1] = 0 := by
        have hL0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) (hsol L (right_mem_Icc.mpr hL.le))
        have hL1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) (hsol L (right_mem_Icc.mpr hL.le))
        simp only [case2RepeatedSol_apply_zero, case2RepeatedSol_apply_one] at hL0 hL1
        rw [funext_iff, Fin.forall_fin_two]
        constructor <;> simp only [case2RepeatedBCMatrix_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply]
        · linear_combination hbc0
        · push_cast at hL0 hL1 ⊢; linear_combination -hL0 + (R₀ : ℂ) * hL1 + hbcL
      have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨![What 0 0, What 0 1], h0_ne, hmat⟩
      rw [case2RepeatedBCMatrix_det_refl_eq a b c d cBar L R₀ hR s, mul_eq_zero] at hdet0
      rcases hdet0 with hexp0 | hroot
      · exact False.elim (Complex.exp_ne_zero _ hexp0)
      · refine Or.inl ?_
        have hfac : ((L : ℂ) / cBar) *
            ((R₀ : ℂ) * ((b : ℂ) + c) + ((a : ℂ) + d - 2 * s)) = 0 := by
          linear_combination hroot
        rcases mul_eq_zero.mp hfac with hdiv0 | hs0
        · exact False.elim ((div_eq_zero_iff.mp hdiv0).elim hL_ne hc_ne)
        · simp only [case2Eigenvalue0_def]; push_cast; linear_combination -hs0 / 2
    · rcases hbc with hb | hc
      · obtain ⟨⟨C₁, C₂⟩, hsol, _⟩ :=
          eq_case2DistinctSol_of_hasDerivWithinAt hL.le hb hcBar hdisc hderiv
        have hdet_raw := case2_refl_forward_det_zero hL ⟨x₀, hx₀, hne⟩
          (fun x hx ↦ by simpa only [case2DistinctSol_def] using hsol x hx) hbc0 hbcL
        have hdet0 : (case2BCMatrix a b c d cBar L R₀ R₀ s).det = 0 := by
          simp only [case2BCMatrix_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]; simpa using hdet_raw
        rw [case2BCMatrix_det_refl_eq a b c d cBar L R₀ hR s, mul_assoc,
          case2Eigvec_refl_factor_eq a b c d cBar R₀ hb hcBar hR s] at hdet0
        exact case2_refl_distinct_solve hL hb hcBar hdisc hdet0
      · obtain ⟨⟨C₁, C₂⟩, hsol, _⟩ :=
          eq_case2DistinctSolAlt_of_hasDerivWithinAt hL.le hc hcBar hdisc hderiv
        have hdet_raw := case2_refl_forward_det_zero hL ⟨x₀, hx₀, hne⟩
          (fun x hx ↦ by simpa only [case2DistinctSolAlt_def] using hsol x hx) hbc0 hbcL
        have hdet0 : (case2BCMatrixAlt a b c d cBar L R₀ R₀ s).det = 0 := by
          simp only [case2BCMatrixAlt_def, Matrix.det_fin_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          simp only [case2EigvecAlt1_apply_one, case2EigvecAlt2_apply_one] at hdet_raw
          linear_combination hdet_raw
        rw [case2BCMatrixAlt_det_refl_eq a b c d cBar L R₀ hR s, mul_assoc,
          case2EigvecAlt_refl_factor_eq a b c d cBar R₀ hc hcBar hR s] at hdet0
        exact case2_refl_distinct_solve hL hc hcBar hdisc hdet0
  · rintro (rfl | ⟨n, hn, hs⟩)
    · exact isContinuousEigenmode_case2Eigenvalue0 a b c d cBar L R₀ R_L hL hcBar hEq hR
    · have hdisc : case2Disc a b c d cBar s ≠ 0 := case2Disc_ne_zero_of_branch hL hcBar hn hs
      have hexp : Complex.exp (case2Eig1 a b c d cBar s * L) =
          Complex.exp (case2Eig2 a b c d cBar s * L) :=
        (exp_case2Eig1_eq_exp_case2Eig2_iff a b c d cBar L hL hcBar hdisc).mpr ⟨n, hn, hs⟩
      rcases hbc with hb | hc
      · refine case2_refl_distinct_mode ((R₀ : ℂ) - case2Eigvec2 a b c d cBar s 1)
          (-(R₀ : ℂ) + case2Eigvec1 a b c d cBar s 1) hL hEq
          (fun x ↦ charSystemMatrix_mulVec_case2Eigvec1 a b c d cBar x s hb hcBar)
          (fun x ↦ charSystemMatrix_mulVec_case2Eigvec2 a b c d cBar x s hb hcBar) hexp ?_
          (by simp; ring) (by rcases hR with rfl | rfl <;> simp <;> ring)
        intro h0
        have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, case2Eigvec1_apply_zero,
          case2Eigvec2_apply_zero, mul_one, Pi.zero_apply] at h00
        exact case2Eigvec1_snd_ne_case2Eigvec2_snd a b c d cBar s hb hcBar hdisc
          (by linear_combination h00)
      · refine case2_refl_distinct_mode (1 - (R₀ : ℂ) * case2EigvecAlt2 a b c d cBar s 0)
          (-(1 - (R₀ : ℂ) * case2EigvecAlt1 a b c d cBar s 0)) hL hEq
          (fun x ↦ charSystemMatrix_mulVec_case2EigvecAlt1 a b c d cBar x s hc hcBar)
          (fun x ↦ charSystemMatrix_mulVec_case2EigvecAlt2 a b c d cBar x s hc hcBar) hexp ?_
          (by simp; ring) (by rcases hR with rfl | rfl <;> simp <;> ring)
        intro h0
        have h01 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, case2EigvecAlt1_apply_one,
          case2EigvecAlt2_apply_one, mul_one, Pi.zero_apply] at h01
        have hRne : (R₀ : ℂ) ≠ 0 := by rcases hR with rfl | rfl <;> norm_num
        have hmulR : (R₀ : ℂ) *
            (case2EigvecAlt1 a b c d cBar s 0 - case2EigvecAlt2 a b c d cBar s 0) = 0 := by
          linear_combination h01
        exact (mul_eq_zero.mp hmulR).elim hRne
          (fun hsub ↦ case2EigvecAlt1_fst_ne_case2EigvecAlt2_fst a b c d cBar s hc hcBar hdisc
            (sub_eq_zero.mp hsub))

end ReflectiveSpectrum

/-! ### 5. Appendix A and Errata Counterexamples -/

section AppendixAErrata

/-- Valid sub-step in Appendix A: if `R₀ * R_L = 0` and `exp(λ₁ L) = exp(λ₂ L)` in the
distinct-eigenvalue regime (`b ≠ 0`, `cBar ≠ 0`, `case2Disc ≠ 0`), `(case2BCMatrix ...).det ≠ 0`.
-/
theorem case2BCMatrix_det_ne_zero_of_mul_eq_zero_of_exp_eq (a b c d cBar L R₀ R_L : ℝ)
    {s : ℂ} (hb : b ≠ 0) (hcBar : cBar ≠ 0) (hR : R₀ * R_L = 0)
    (hdisc : case2Disc a b c d cBar s ≠ 0) (hexp : Complex.exp (case2Eig1 a b c d cBar s * L) =
      Complex.exp (case2Eig2 a b c d cBar s * L)) :
    (case2BCMatrix a b c d cBar L R₀ R_L s).det ≠ 0 := by
  have hv := case2Eigvec1_snd_ne_case2Eigvec2_snd a b c d cBar s hb hcBar hdisc
  rw [case2BCMatrix_det_eq, hexp]
  have hsimp : Complex.exp (case2Eig2 a b c d cBar s * L) *
        (-1 + (R_L : ℂ) * case2Eigvec1 a b c d cBar s 1) *
        (-(R₀ : ℂ) + case2Eigvec2 a b c d cBar s 1) +
      Complex.exp (case2Eig2 a b c d cBar s * L) *
        (1 - (R_L : ℂ) * case2Eigvec2 a b c d cBar s 1) *
        (-(R₀ : ℂ) + case2Eigvec1 a b c d cBar s 1) =
      Complex.exp (case2Eig2 a b c d cBar s * L) *
        (case2Eigvec1 a b c d cBar s 1 - case2Eigvec2 a b c d cBar s 1) := by
    rcases mul_eq_zero.mp hR with h0 | h0 <;> rw [h0] <;> simp <;> ring
  rw [hsimp]; exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr hv)

private lemma appendixA_witness_props :
    let b : ℝ := 1 / Real.sinh 1
    let s : ℂ := -((Real.cosh 1 / Real.sinh 1 : ℝ) : ℂ)
    b ≠ 0 ∧ case2Disc 0 b b 0 1 s = 4 ∧
      case2Eig1 0 b b 0 1 s = 1 ∧ case2Eig2 0 b b 0 1 s = -1 ∧
      case2Eigvec1 0 b b 0 1 s 1 = -((Real.exp 1 : ℝ) : ℂ) ∧
      case2Eigvec2 0 b b 0 1 s 1 = -((Real.exp (-1) : ℝ) : ℂ) ∧
      (case2BCMatrix 0 b b 0 1 1 0 0 s).det = 0 := by
  intro b s
  have hsinh_ne : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hb_ne : b ≠ 0 := div_ne_zero one_ne_zero hsinh_ne
  have hsinhC : (Complex.sinh 1 : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_sinh] using Complex.ofReal_ne_zero.mpr hsinh_ne
  have hdisc : case2Disc 0 b b 0 1 s = 4 := by
    rw [case2Disc_eq 0 b b 0 1 one_ne_zero s]
    simp only [s, b, Complex.ofReal_zero, add_zero, zero_div, sub_zero, Complex.ofReal_one,
      one_pow, div_one]; push_cast; field_simp [hsinhC]
    have hcs : Complex.cosh (1 : ℂ) ^ 2 = 1 + Complex.sinh 1 ^ 2 :=
      eq_add_of_sub_eq (Complex.cosh_sq_sub_sinh_sq 1)
    rw [hcs]; ring
  have hsqrt : (case2Disc 0 b b 0 1 s).sqrt = 2 := by
    have hsq : ((case2Disc 0 b b 0 1 s).sqrt) ^ 2 = 2 ^ 2 := by
      rw [Complex.sq_sqrt, hdisc]; norm_num
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id fun h ↦ by
      have hr := Complex.sqrt_re_nonneg (case2Disc 0 b b 0 1 s); rw [h] at hr; norm_num at hr
  have he1 : case2Eig1 0 b b 0 1 s = 1 := by simp only [case2Eig1_def, hsqrt]; norm_num
  have he2 : case2Eig2 0 b b 0 1 s = -1 := by simp only [case2Eig2_def, hsqrt]; norm_num
  have hv1 : case2Eigvec1 0 b b 0 1 s 1 = -((Real.exp 1 : ℝ) : ℂ) := by
    simp only [case2Eigvec1_apply_one, he1, s, b]
    push_cast; field_simp [hsinhC]; rw [← Complex.cosh_add_sinh 1]; ring
  have hv2 : case2Eigvec2 0 b b 0 1 s 1 = -((Real.exp (-1) : ℝ) : ℂ) := by
    simp only [case2Eigvec2_apply_one, he2, s, b]
    push_cast; field_simp [hsinhC]; rw [← Complex.cosh_sub_sinh 1]; ring
  have hdet : (case2BCMatrix 0 b b 0 1 1 0 0 s).det = 0 := by
    rw [case2BCMatrix_det_eq, he1, he2, hv1, hv2]
    simp only [Complex.ofReal_zero, Complex.ofReal_one]; push_cast; ring_nf
  exact ⟨hb_ne, hdisc, he1, he2, hv1, hv2, hdet⟩

/-- Counterexample disproving the Appendix A and Section 3.2 claim that `R₀ * R_L = 0` gives an
empty Case 2 continuous spectrum: `a = d = 0`, `cBar = 1`, `L = 1`, `b = c = 1 / sinh 1`,
`R₀ = R_L = 0`, `s = -cosh 1 / sinh 1` yields a nontrivial `IsContinuousEigenmode`. -/
theorem disproof_appendixA_case2_no_spectrum :
    let b : ℝ := 1 / Real.sinh 1
    let s : ℂ := -((Real.cosh 1 / Real.sinh 1 : ℝ) : ℂ)
    (0 : ℝ) * 0 = 0 ∧ b ≠ 0 ∧ case2Disc 0 b b 0 1 s ≠ 0 ∧
      (case2BCMatrix 0 b b 0 1 1 0 0 s).det = 0 ∧
      ∃ What, IsContinuousEigenmode (fun _ ↦ 0) (fun _ ↦ b) (fun _ ↦ b)
        (fun _ ↦ 0) (fun _ ↦ 1) 1 0 0 s What := by
  intro b s
  obtain ⟨hb_ne, hdisc, he1, he2, hv1, hv2, hdet⟩ := appendixA_witness_props
  refine ⟨mul_zero 0, hb_ne, by rw [hdisc]; norm_num, hdet, ?_⟩
  let C₁ : ℂ := Real.exp (-1); let C₂ : ℂ := -Real.exp 1
  refine ⟨case2DistinctSol 0 b b 0 1 s C₁ C₂, isContinuousEigenmode_iff.mpr
    ⟨⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro h0
    have hre := congrArg Complex.re (congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0)
    simp only [case2DistinctSol_apply_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Pi.zero_apply,
      Complex.zero_re, C₁, C₂] at hre
    exact (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)).ne (by linarith)
  · exact fun x _ ↦
      (hasDerivAt_case2DistinctSol 0 b b 0 1 s C₁ C₂ x hb_ne one_ne_zero).hasDerivWithinAt
  · simp only [case2DistinctSol_apply_zero, case2DistinctSol_apply_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, C₁, C₂]; rw [hv1, hv2]; push_cast; ring
  · simp only [case2DistinctSol_apply_zero, case2DistinctSol_apply_one, Complex.ofReal_one,
      mul_one, Complex.ofReal_zero, zero_mul, C₁, C₂]; rw [he1, he2]; push_cast; ring_nf

/-- Disproof of the Appendix A implication (`\eqref{eqn: detA_3}`): `R₀ = 0`, `case2Disc ≠ 0`,
`exp(λ₁ L) ≠ exp(λ₂ L)`, and `det A(s) = 0` do not force both terms of `\eqref{eqn: detA_3}` to
vanish. -/
theorem disproof_appendixA_detA3_implication :
    ¬ ∀ a b c d cBar L R_L : ℝ, ∀ s : ℂ,
      0 < L → 0 < cBar → R_L ∈ Icc (-1) 1 → b ≠ 0 → case2Disc a b c d cBar s ≠ 0 →
      Complex.exp (case2Eig1 a b c d cBar s * L) ≠
        Complex.exp (case2Eig2 a b c d cBar s * L) →
      (case2BCMatrix a b c d cBar L 0 R_L s).det = 0 →
      (-1 + (R_L : ℂ) * case2Eigvec1 a b c d cBar s 1) * case2Eigvec2 a b c d cBar s 1 = 0 ∧
        (1 - (R_L : ℂ) * case2Eigvec2 a b c d cBar s 1) * case2Eigvec1 a b c d cBar s 1 = 0 := by
  intro h
  let b : ℝ := 1 / Real.sinh 1; let s : ℂ := -((Real.cosh 1 / Real.sinh 1 : ℝ) : ℂ)
  obtain ⟨hb_ne, hdisc, he1, he2, _, hv2, hdet⟩ := appendixA_witness_props
  have hexp_ne : Complex.exp (case2Eig1 0 b b 0 1 s * (1 : ℝ)) ≠
      Complex.exp (case2Eig2 0 b b 0 1 s * (1 : ℝ)) := by
    rw [he1, he2]; intro heq; simp only [Complex.ofReal_one, mul_one] at heq
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp] at heq
    exact (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)).ne (Complex.ofReal_inj.mp heq).symm
  have hfac1 := (h 0 b b 0 1 1 0 s one_pos one_pos ⟨by norm_num, by norm_num⟩ hb_ne
    (by rw [hdisc]; norm_num) hexp_ne hdet).1
  rw [hv2] at hfac1; simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_one_mul, neg_neg,
    Complex.ofReal_eq_zero] at hfac1
  exact (Real.exp_pos (-1)).ne' hfac1

/-- Counterexample in the repeated-eigenvalue regime (`case2Disc = 0`) showing that `R₀ * R_L = 0`
does not exclude continuous eigenmodes (`a = d = 0`, `b = -1/2`, `c = -2`, `cBar = 1`, `L = 1`,
`R₀ = 0`, `R_L = -1`, `s = 1`). -/
theorem disproof_case2_repeated_no_spectrum_of_mul_eq_zero :
    (0 : ℝ) * (-1) = 0 ∧ case2Disc 0 (-1 / 2) (-2) 0 1 1 = 0 ∧
      (case2RepeatedBCMatrix 0 (-1 / 2) (-2) 0 1 1 0 (-1) 1).det = 0 ∧
      ∃ What, IsContinuousEigenmode (fun _ ↦ 0) (fun _ ↦ -1 / 2) (fun _ ↦ -2)
        (fun _ ↦ 0) (fun _ ↦ 1) 1 0 (-1) 1 What := by
  have hdisc : case2Disc 0 (-1 / 2) (-2) 0 1 1 = 0 := by
    rw [case2Disc_eq 0 (-1 / 2) (-2) 0 1 one_ne_zero 1]; norm_num
  have hdet : (case2RepeatedBCMatrix 0 (-1 / 2) (-2) 0 1 1 0 (-1) 1).det = 0 := by
    rw [case2RepeatedBCMatrix_det_eq]; norm_num
  refine ⟨zero_mul _, hdisc, hdet, case2RepeatedSol 0 (-1 / 2) (-2) 0 1 1 1 0, ?_⟩
  rw [isContinuousEigenmode_iff]; refine ⟨⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have h00 : (1 : ℂ) = 0 := by simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
    exact one_ne_zero h00
  · exact fun x _ ↦
      (hasDerivAt_case2RepeatedSol 0 (-1 / 2) (-2) 0 1 1 1 0 x one_ne_zero hdisc).hasDerivWithinAt
  · simp
  · simp [case2RepeatedEig_def]; norm_num

end AppendixAErrata

end Papers.arxiv_2412_05399
