module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814,
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.BurgersHJRecovery
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degenerate Ellipticity and Acoustic Null Modes for Burgers–HJ

This module formalizes the local degenerate ellipticity analysis, $4$-tensor derivative derivation
from the DtP flux matrix, $4 \times 4$ ellipticity matrix, quadratic-form and double-contraction
identities, acoustic matrix, and rank-one null-direction classifications for both the inviscid
($\nu = 0$) and viscous ($\nu \neq 0$) Burgers–HJ dual formulations in Sections 3.1 and 5.3 of
Kouskiya and Acharya, *Inviscid Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `burgersHJDualJet`, `abs_lam_lt_of_burgersHJDualJet_norm_lt`, `add_lam_pos_of_mem_nhd`:
  six-component dual 1-jet $\mathcal{D} = (\lambda, \gamma, \partial_t\lambda, \partial_x\lambda,
  \partial_t\gamma, \partial_x\gamma) \in \mathbb{R}^6$ and conservative neighborhood bounds
  $\|\mathcal{D}\| < \beta_u \implies \beta_u + \lambda > 0$.
* `viscousBurgersHJFluxEntry`, `viscousBurgersHJEllipticTensor`, `burgersHJEllipticTensor`,
  `hasDerivAt_viscousBurgersHJFluxEntry`: DtP flux matrix $\mathcal{F}_{ij}$ and its partial
  derivatives $\mathbb{A}_{ijk\ell} = \partial\mathcal{F}_{ij} / \partial(\nabla D)_{k\ell}$.
* `viscousBurgersHJEllipticMatrix`, `burgersHJEllipticMatrix`,
  `viscousBurgersHJEllipticMatrix_quadForm`, `viscousBurgersHJEllipticTensor_doubleContraction`,
  `posSemidef_viscousBurgersHJEllipticMatrix_of_pos`,
  `posSemidef_viscousBurgersHJEllipticMatrix_of_mem_nhd`,
  `not_posSemidef_viscousBurgersHJEllipticMatrix_of_betaY_neg`,
  `not_posSemidef_viscousBurgersHJEllipticMatrix_of_add_neg`,
  `burgersHJEllipticTensor_doubleContraction_eq_zero_iff`,
  `viscousBurgersHJEllipticTensor_doubleContraction_eq_zero_iff`:
  $4 \times 4$ ellipticity matrix, positive semi-definiteness on the conservative ball, threshold
  sharpness, and double-contraction nullspace characterizations.
* `viscousBurgersHJAcousticMatrix`, `burgersHJAcousticMatrix`,
  `burgersHJAcousticMatrix_eq_rankOne`, `det_viscousBurgersHJAcousticMatrix`,
  `rankOne_doubleContraction_eq_acoustic`, `burgersHJEllipticTensor_loss_of_ellipticity`,
  `viscousBurgersHJEllipticTensor_rankOne_eq_zero_iff`,
  `viscousBurgersHJEllipticTensor_rankOne_eq_zero_unit_iff`:
  acoustic matrices, determinants, inviscid loss of ellipticity along every nonzero direction,
  and viscous rank-one null-mode restriction to temporal normals $\pm (1, 0)$.
* `hjWitness_dualJet_norm_lt`, `hjWitness_ellipticMatrix_posSemidef`:
  specialization to the concrete dual solution witness `hjWitnessDualLam` / `hjWitnessDualGam`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v1`).
- Line 318: `burgersHJDualJet`.
- Lines 363–410, `\label{eq:HJ_ellipticity_matrix}`: `viscousBurgersHJFluxEntry`,
  `burgersHJEllipticTensor`, `burgersHJEllipticMatrix`, `burgersHJEllipticMatrix_quadForm`,
  `posSemidef_burgersHJEllipticMatrix_of_pos`,
  `burgersHJEllipticTensor_doubleContraction_eq_zero_iff`, `burgersHJAcousticMatrix`,
  `burgersHJAcousticMatrix_eq_rankOne`, `burgersHJEllipticTensor_loss_of_ellipticity`.
- Lines 1132–1144: `viscousBurgersHJEllipticTensor`, `hasDerivAt_viscousBurgersHJFluxEntry`,
  `viscousBurgersHJEllipticMatrix`, `viscousBurgersHJEllipticMatrix_quadForm`,
  `posSemidef_viscousBurgersHJEllipticMatrix_of_mem_nhd`,
  `viscousBurgersHJEllipticTensor_doubleContraction_eq_zero_iff`,
  `viscousBurgersHJAcousticMatrix`, `det_viscousBurgersHJAcousticMatrix`,
  `viscousBurgersHJEllipticTensor_rankOne_eq_zero_unit_iff`.

## Formalization Notes

* On line 410 of `main.tex`, the inviscid acoustic matrix entry
  identity prints $\mathbb{A}_{ijk\ell} n_j n_\ell = \frac{1}{\beta_Y} n_i n_j$ with repeated
  index $j$ rather than $k$ on the right-hand side; the mathematically valid formula is
  $\frac{1}{\beta_Y} n_i n_k$ (`burgersHJAcousticMatrix_eq_rankOne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter
open scoped Matrix

/-! ### Dual 1-jet in ℝ⁶ and conservative neighborhood bounds -/

section DualJet

/-- Dual 1-jet array $\mathcal{D}(x, t) = (\lambda, \gamma, \partial_t\lambda, \partial_x\lambda,
\partial_t\gamma, \partial_x\gamma)(x, t) \in \mathbb{R}^6$ equipped with the Euclidean norm. -/
def burgersHJDualJet (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 6) :=
  !₂[lam p, gam p, partialT lam p.1 p.2, partialX lam p.1 p.2,
    partialT gam p.1 p.2, partialX gam p.1 p.2]
theorem burgersHJDualJet_def :
    burgersHJDualJet = fun lam gam p ↦
      !₂[lam p, gam p, partialT lam p.1 p.2, partialX lam p.1 p.2,
        partialT gam p.1 p.2, partialX gam p.1 p.2] := (rfl)
theorem burgersHJDualJet_apply (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p =
      !₂[lam p, gam p, partialT lam p.1 p.2, partialX lam p.1 p.2,
        partialT gam p.1 p.2, partialX gam p.1 p.2] := (rfl)

@[simp, grind =] theorem burgersHJDualJet_zero (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 0 = lam p := (rfl)
@[simp, grind =] theorem burgersHJDualJet_one (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 1 = gam p := (rfl)
@[simp, grind =] theorem burgersHJDualJet_two (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 2 = partialT lam p.1 p.2 := (rfl)
@[simp, grind =] theorem burgersHJDualJet_three (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 3 = partialX lam p.1 p.2 := (rfl)
@[simp, grind =] theorem burgersHJDualJet_four (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 4 = partialT gam p.1 p.2 := (rfl)
@[simp, grind =] theorem burgersHJDualJet_five (lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDualJet lam gam p 5 = partialX gam p.1 p.2 := (rfl)

/-- Membership of `burgersHJDualJet` in the ball of radius $\beta_u$ implies $|\lambda(p)| <
\beta_u$. -/
theorem abs_lam_lt_of_burgersHJDualJet_norm_lt {βu : ℝ} {lam gam : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ‖burgersHJDualJet lam gam p‖ < βu) : |lam p| < βu := by
  have hle : |burgersHJDualJet lam gam p 0| ≤ ‖burgersHJDualJet lam gam p‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (burgersHJDualJet lam gam p) 0
  simpa only [burgersHJDualJet_zero] using hle.trans_lt h

/-- Every point $a$ in the conservative neighborhood $\mathcal{N} = \{a \in \mathbb{R}^6 :
\|a\|_{\mathbb{R}^6} < \beta_u\}$ satisfies $\beta_u + a_0 > 0$. -/
theorem add_lam_pos_of_mem_nhd {βu : ℝ} {a : EuclideanSpace ℝ (Fin 6)} (ha : ‖a‖ < βu) :
    0 < βu + a 0 := by
  have h0 : |a 0| < βu := (Real.norm_eq_abs (a 0) ▸ PiLp.norm_apply_le a 0).trans_lt ha
  linarith [neg_abs_le (a 0)]

/-- Specialization of `add_lam_pos_of_mem_nhd` to `burgersHJDualJet`. -/
theorem add_lam_pos_of_burgersHJDualJet_norm_lt {βu : ℝ} {lam gam : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ‖burgersHJDualJet lam gam p‖ < βu) : 0 < βu + lam p :=
  burgersHJDualJet_zero lam gam p ▸ add_lam_pos_of_mem_nhd h

end DualJet

/-! ### DtP flux matrix and derivative derivation of the ellipticity 4-tensor -/

section FluxAndTensor

/-- DtP flux matrix $\mathcal{F}_{ij}(\nabla D)$ for the viscous first-order Burgers–HJ system
in $(t, x)$ divergence order, with $\nabla D = \begin{bmatrix} \partial_t\lambda & \partial_x\lambda
\\ \partial_t\gamma & \partial_x\gamma \end{bmatrix}$, $\mathcal{F}_{00} = \mathcal{F}_{11} =
\hat{Y}$, $\mathcal{F}_{01} = -\nu\hat{u}$, and $\mathcal{F}_{10} = 0$. -/
def viscousBurgersHJFluxEntry (ν βY βu YBar uBar lam gam : ℝ)
    (gradD : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  if i = j then burgersHJDtPYFormula βY YBar (gradD 0 0) (gradD 1 1)
  else if i = 0 then -ν * viscousBurgersHJDtPUFormula ν βu uBar lam gam (gradD 0 1)
  else 0
theorem viscousBurgersHJFluxEntry_def :
    viscousBurgersHJFluxEntry = fun ν βY βu YBar uBar lam gam gradD i j ↦
      if i = j then burgersHJDtPYFormula βY YBar (gradD 0 0) (gradD 1 1)
      else if i = 0 then -ν * viscousBurgersHJDtPUFormula ν βu uBar lam gam (gradD 0 1)
      else 0 := (rfl)
@[simp, grind =]
theorem viscousBurgersHJFluxEntry_apply (ν βY βu YBar uBar lam gam : ℝ)
    (gradD : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    viscousBurgersHJFluxEntry ν βY βu YBar uBar lam gam gradD i j =
      if i = j then burgersHJDtPYFormula βY YBar (gradD 0 0) (gradD 1 1)
      else if i = 0 then -ν * viscousBurgersHJDtPUFormula ν βu uBar lam gam (gradD 0 1)
      else 0 := (rfl)

/-- Viscous Burgers–HJ ellipticity $4$-tensor $\mathbb{A}_{ijk\ell} = \frac{\partial
\mathcal{F}_{ij}}{\partial(\nabla D)_{k\ell}}$ with nonzero entries $1 / \beta_Y$ at $(0,0,0,0),
(0,0,1,1), (1,1,0,0), (1,1,1,1)$ and $\nu^2 / (\beta_u + \lambda)$ at $(0,1,0,1)$. -/
def viscousBurgersHJEllipticTensor (ν βY βu lam : ℝ) (i j k l : Fin 2) : ℝ :=
  (if i = j ∧ k = l then 1 / βY else 0) +
    if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then ν ^ 2 / (βu + lam) else 0
theorem viscousBurgersHJEllipticTensor_def :
    viscousBurgersHJEllipticTensor = fun ν βY βu lam i j k l ↦
      (if i = j ∧ k = l then 1 / βY else 0) +
        if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then ν ^ 2 / (βu + lam) else 0 := (rfl)
@[simp, grind =]
theorem viscousBurgersHJEllipticTensor_apply (ν βY βu lam : ℝ) (i j k l : Fin 2) :
    viscousBurgersHJEllipticTensor ν βY βu lam i j k l =
      (if i = j ∧ k = l then 1 / βY else 0) +
        if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then ν ^ 2 / (βu + lam) else 0 := (rfl)

/-- Inviscid Burgers–HJ ellipticity $4$-tensor $\mathbb{A}_{ijk\ell}$ ($\nu = 0$ specialization),
equal to $1 / \beta_Y$ when $i = j$ and $k = \ell$, and $0$ otherwise. -/
def burgersHJEllipticTensor (βY : ℝ) (i j k l : Fin 2) : ℝ :=
  if i = j ∧ k = l then 1 / βY else 0
theorem burgersHJEllipticTensor_def :
    burgersHJEllipticTensor = fun βY i j k l ↦ if i = j ∧ k = l then 1 / βY else 0 := (rfl)
@[simp, grind =]
theorem burgersHJEllipticTensor_apply (βY : ℝ) (i j k l : Fin 2) :
    burgersHJEllipticTensor βY i j k l = if i = j ∧ k = l then 1 / βY else 0 := (rfl)

/-- Specialization of `viscousBurgersHJEllipticTensor` at $\nu = 0$ equals
`burgersHJEllipticTensor`. -/
@[simp]
theorem viscousBurgersHJEllipticTensor_zero_nu (βY βu lam : ℝ) :
    viscousBurgersHJEllipticTensor 0 βY βu lam = burgersHJEllipticTensor βY := by
  ext i j k l; simp

private lemma update_entry (gradD : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (s : ℝ) (a b : Fin 2) :
    Function.update gradD k (Function.update (gradD k) l s) a b =
      if a = k ∧ b = l then s else gradD a b := by
  by_cases ha : a = k <;> by_cases hb : b = l <;> simp [ha, hb]

private lemma hasDerivAt_dtPY_update {βY : ℝ} (hβY : βY ≠ 0) (YBar : ℝ)
    (gradD : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    HasDerivAt
      (fun s ↦ burgersHJDtPYFormula βY YBar
        (Function.update gradD k (Function.update (gradD k) l s) 0 0)
        (Function.update gradD k (Function.update (gradD k) l s) 1 1))
      (if k = l then 1 / βY else 0) (gradD k l) := by
  fin_cases k <;> fin_cases l <;>
    simp only [update_entry, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, and_self, and_false, false_and]
  · exact hasDerivAt_burgersHJDtPYFormula_dtLam hβY YBar (gradD 0 0) (gradD 1 1)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_burgersHJDtPYFormula_dxGam hβY YBar (gradD 0 0) (gradD 1 1)

private lemma hasDerivAt_negNu_dtPU_update {ν βu uBar lam gam : ℝ} (hden : βu + lam ≠ 0)
    (gradD : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    HasDerivAt
      (fun s ↦ -ν * viscousBurgersHJDtPUFormula ν βu uBar lam gam
        (Function.update gradD k (Function.update (gradD k) l s) 0 1))
      (if k = 0 ∧ l = 1 then ν ^ 2 / (βu + lam) else 0) (gradD k l) := by
  fin_cases k <;> fin_cases l <;>
    simp only [update_entry, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, and_self, and_false, false_and]
  · exact hasDerivAt_const _ _
  · refine ((hasDerivAt_viscousBurgersHJDtPUFormula_dxLam hden).const_mul (-ν)).congr_deriv ?_
    ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- **Derivative derivation of the ellipticity $4$-tensor**: differentiating
`viscousBurgersHJFluxEntry` with respect to the $(k, \ell)$ entry of $\nabla D$ yields
`viscousBurgersHJEllipticTensor ν βY βu lam i j k l`. -/
theorem hasDerivAt_viscousBurgersHJFluxEntry {ν βY βu YBar uBar lam gam : ℝ}
    (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) (gradD : Fin 2 → Fin 2 → ℝ) (i j k l : Fin 2) :
    HasDerivAt
      (fun s ↦ viscousBurgersHJFluxEntry ν βY βu YBar uBar lam gam
        (Function.update gradD k (Function.update (gradD k) l s)) i j)
      (viscousBurgersHJEllipticTensor ν βY βu lam i j k l) (gradD k l) := by
  fin_cases i <;> fin_cases j <;>
    simp only [viscousBurgersHJFluxEntry_apply, viscousBurgersHJEllipticTensor_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, true_and, false_and,
      add_zero, zero_add]
  · exact hasDerivAt_dtPY_update hβY YBar gradD k l
  · exact hasDerivAt_negNu_dtPU_update hden gradD k l
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_dtPY_update hβY YBar gradD k l

end FluxAndTensor

/-! ### 4 × 4 ellipticity matrix, quadratic forms, double contraction, and PosSemidef -/

section EllipticityMatrix

/-- The $4 \times 4$ viscous Burgers–HJ ellipticity matrix in row-major $(11, 12, 21, 22)$
indexing (`0, 1, 2, 3`), representing $\mathbb{A}_{ijk\ell}$ as a symmetric matrix on
$\mathbb{R}^4$. -/
def viscousBurgersHJEllipticMatrix (ν βY βu lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun p q ↦
    (if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0) +
      if p = 1 ∧ q = 1 then ν ^ 2 / (βu + lam) else 0
theorem viscousBurgersHJEllipticMatrix_def :
    viscousBurgersHJEllipticMatrix = fun ν βY βu lam ↦
      Matrix.of fun p q ↦
        (if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0) +
          if p = 1 ∧ q = 1 then ν ^ 2 / (βu + lam) else 0 := (rfl)
@[simp, grind =]
theorem viscousBurgersHJEllipticMatrix_apply (ν βY βu lam : ℝ) (p q : Fin 4) :
    viscousBurgersHJEllipticMatrix ν βY βu lam p q =
      (if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0) +
        if p = 1 ∧ q = 1 then ν ^ 2 / (βu + lam) else 0 := (rfl)

/-- The $4 \times 4$ inviscid Burgers–HJ ellipticity matrix ($\nu = 0$ specialization). -/
def burgersHJEllipticMatrix (βY : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun p q ↦ if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0
theorem burgersHJEllipticMatrix_def :
    burgersHJEllipticMatrix = fun βY ↦
      Matrix.of fun p q ↦ if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0 := (rfl)
@[simp, grind =]
theorem burgersHJEllipticMatrix_apply (βY : ℝ) (p q : Fin 4) :
    burgersHJEllipticMatrix βY p q =
      if (p = 0 ∨ p = 3) ∧ (q = 0 ∨ q = 3) then 1 / βY else 0 := (rfl)

/-- Specialization of `viscousBurgersHJEllipticMatrix` at $\nu = 0$ equals
`burgersHJEllipticMatrix`. -/
@[simp]
theorem viscousBurgersHJEllipticMatrix_zero_nu (βY βu lam : ℝ) :
    viscousBurgersHJEllipticMatrix 0 βY βu lam = burgersHJEllipticMatrix βY := by
  ext p q; simp

/-- Symmetry ($A^\top = A$) of `viscousBurgersHJEllipticMatrix`. -/
theorem isSymm_viscousBurgersHJEllipticMatrix (ν βY βu lam : ℝ) :
    (viscousBurgersHJEllipticMatrix ν βY βu lam).IsSymm := by
  ext p q; fin_cases p <;> fin_cases q <;> simp

/-- Symmetry ($A^\top = A$) of `burgersHJEllipticMatrix`. -/
theorem isSymm_burgersHJEllipticMatrix (βY : ℝ) :
    (burgersHJEllipticMatrix βY).IsSymm :=
  viscousBurgersHJEllipticMatrix_zero_nu βY 0 0 ▸ isSymm_viscousBurgersHJEllipticMatrix 0 βY 0 0

/-- Determinant of `viscousBurgersHJEllipticMatrix` vanishes identically (row `2`, corresponding
to index `21`, is zero). -/
@[simp]
theorem det_viscousBurgersHJEllipticMatrix (ν βY βu lam : ℝ) :
    (viscousBurgersHJEllipticMatrix ν βY βu lam).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (i := 2) fun j ↦ by fin_cases j <;> simp

/-- Determinant of `burgersHJEllipticMatrix` vanishes identically. -/
@[simp]
theorem det_burgersHJEllipticMatrix (βY : ℝ) : (burgersHJEllipticMatrix βY).det = 0 := by
  simpa using det_viscousBurgersHJEllipticMatrix 0 βY 0 0

/-- **Exact quadratic form** of `viscousBurgersHJEllipticMatrix`:
$c^\top A c = (c_0 + c_3)^2 / \beta_Y + c_1^2 \nu^2 / (\beta_u + \lambda)$. -/
theorem viscousBurgersHJEllipticMatrix_quadForm (ν βY βu lam : ℝ) (c : Fin 4 → ℝ) :
    c ⬝ᵥ (viscousBurgersHJEllipticMatrix ν βY βu lam *ᵥ c) =
      (c 0 + c 3) ^ 2 / βY + c 1 ^ 2 * ν ^ 2 / (βu + lam) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue,
    viscousBurgersHJEllipticMatrix_apply, Fin.reduceEq, or_self, ↓reduceIte,
    or_false, false_or, add_zero, zero_add, and_true,
    and_false, zero_mul, mul_zero]
  ring

/-- **Exact quadratic form** of `burgersHJEllipticMatrix`:
$c^\top A c = (c_0 + c_3)^2 / \beta_Y$. -/
theorem burgersHJEllipticMatrix_quadForm (βY : ℝ) (c : Fin 4 → ℝ) :
    c ⬝ᵥ (burgersHJEllipticMatrix βY *ᵥ c) = (c 0 + c 3) ^ 2 / βY := by
  simpa using viscousBurgersHJEllipticMatrix_quadForm 0 βY 0 0 c

/-- **Double contraction identity** for `viscousBurgersHJEllipticTensor` on $2 \times 2$
matrices $C$: $C : \mathbb{A} C = (C_{00} + C_{11})^2 / \beta_Y + C_{01}^2 \nu^2 / (\beta_u +
\lambda)$. -/
theorem viscousBurgersHJEllipticTensor_doubleContraction (ν βY βu lam : ℝ)
    (C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      C i j * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * C k l) =
      (C 0 0 + C 1 1) ^ 2 / βY + (C 0 1) ^ 2 * ν ^ 2 / (βu + lam) := by
  simp only [Fin.sum_univ_two, Fin.isValue, viscousBurgersHJEllipticTensor_apply, Fin.reduceEq,
    and_self, ↓reduceIte, and_false, false_and, add_zero, zero_add, mul_zero, zero_mul]
  ring

/-- **Double contraction identity** for `burgersHJEllipticTensor` on $2 \times 2$ matrices $C$:
$C : \mathbb{A} C = (C_{00} + C_{11})^2 / \beta_Y$. -/
theorem burgersHJEllipticTensor_doubleContraction (βY : ℝ) (C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      C i j * burgersHJEllipticTensor βY i j k l * C k l) =
      (C 0 0 + C 1 1) ^ 2 / βY := by
  simpa using viscousBurgersHJEllipticTensor_doubleContraction 0 βY 0 0 C

/-- Equivalence between double contraction against `viscousBurgersHJEllipticTensor` and the
quadratic form of `viscousBurgersHJEllipticMatrix` under row-major vectorization. -/
theorem viscousBurgersHJEllipticTensor_doubleContraction_eq_quadForm (ν βY βu lam : ℝ)
    (C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      C i j * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * C k l) =
      ![C 0 0, C 0 1, C 1 0, C 1 1] ⬝ᵥ
        (viscousBurgersHJEllipticMatrix ν βY βu lam *ᵥ ![C 0 0, C 0 1, C 1 0, C 1 1]) := by
  rw [viscousBurgersHJEllipticTensor_doubleContraction, viscousBurgersHJEllipticMatrix_quadForm]
  rfl

/-- Positive semi-definiteness of `viscousBurgersHJEllipticMatrix` whenever $\beta_Y > 0$ and
$\beta_u + \lambda > 0$. -/
theorem posSemidef_viscousBurgersHJEllipticMatrix_of_pos {ν βY βu lam : ℝ} (hβY : 0 < βY)
    (hden : 0 < βu + lam) : (viscousBurgersHJEllipticMatrix ν βY βu lam).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨isSymm_viscousBurgersHJEllipticMatrix ν βY βu lam, fun c ↦ ?_⟩
  rw [star_trivial, viscousBurgersHJEllipticMatrix_quadForm]
  exact add_nonneg (div_nonneg (sq_nonneg _) hβY.le)
    (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le)

/-- At $\lambda = 0$, `viscousBurgersHJEllipticMatrix` is positive semi-definite whenever
$\beta_Y > 0$ and $\beta_u > 0$. -/
theorem posSemidef_viscousBurgersHJEllipticMatrix_zero_lam {ν βY βu : ℝ} (hβY : 0 < βY)
    (hβu : 0 < βu) : (viscousBurgersHJEllipticMatrix ν βY βu 0).PosSemidef :=
  posSemidef_viscousBurgersHJEllipticMatrix_of_pos hβY (by rwa [add_zero])

/-- **Conservative neighborhood degenerate ellipticity**: for any $a \in \mathcal{N} =
\{a \in \mathbb{R}^6 : \|a\|_{\mathbb{R}^6} < \beta_u\}$ and $\beta_Y > 0$,
`viscousBurgersHJEllipticMatrix ν βY βu (a 0)` is positive semi-definite. -/
theorem posSemidef_viscousBurgersHJEllipticMatrix_of_mem_nhd {ν βY βu : ℝ} (hβY : 0 < βY)
    {a : EuclideanSpace ℝ (Fin 6)} (ha : ‖a‖ < βu) :
    (viscousBurgersHJEllipticMatrix ν βY βu (a 0)).PosSemidef :=
  posSemidef_viscousBurgersHJEllipticMatrix_of_pos hβY (add_lam_pos_of_mem_nhd ha)

/-- Specialization of `posSemidef_viscousBurgersHJEllipticMatrix_of_mem_nhd` to
`burgersHJDualJet`. -/
theorem posSemidef_viscousBurgersHJEllipticMatrix_burgersHJDualJet {ν βY βu : ℝ} (hβY : 0 < βY)
    {lam gam : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : ‖burgersHJDualJet lam gam p‖ < βu) :
    (viscousBurgersHJEllipticMatrix ν βY βu (lam p)).PosSemidef :=
  posSemidef_viscousBurgersHJEllipticMatrix_of_pos hβY
    (add_lam_pos_of_burgersHJDualJet_norm_lt ha)

/-- Positive semi-definiteness of `burgersHJEllipticMatrix` whenever $\beta_Y > 0$. -/
theorem posSemidef_burgersHJEllipticMatrix_of_pos {βY : ℝ} (hβY : 0 < βY) :
    (burgersHJEllipticMatrix βY).PosSemidef := by
  simpa using
    posSemidef_viscousBurgersHJEllipticMatrix_of_pos (ν := 0) (βu := 1) (lam := 0) hβY
      (by norm_num)

/-- Sharpness of the $\beta_Y > 0$ threshold: for $\beta_Y < 0$,
`viscousBurgersHJEllipticMatrix` is not positive semi-definite. -/
theorem not_posSemidef_viscousBurgersHJEllipticMatrix_of_betaY_neg {ν βY βu lam : ℝ}
    (hβY : βY < 0) : ¬ (viscousBurgersHJEllipticMatrix ν βY βu lam).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0, 0, 0]
  rw [star_trivial, viscousBurgersHJEllipticMatrix_quadForm] at hnn
  change 0 ≤ (1 + 0) ^ 2 / βY + 0 ^ 2 * ν ^ 2 / (βu + lam) at hnn
  norm_num at hnn
  linarith [div_neg_of_pos_of_neg zero_lt_one hβY]

/-- Sharpness of the $\beta_u + \lambda > 0$ threshold for $\nu \neq 0$: for $\beta_u + \lambda
< 0$, `viscousBurgersHJEllipticMatrix` is not positive semi-definite. -/
theorem not_posSemidef_viscousBurgersHJEllipticMatrix_of_add_neg {ν βY βu lam : ℝ} (hν : ν ≠ 0)
    (hneg : βu + lam < 0) : ¬ (viscousBurgersHJEllipticMatrix ν βY βu lam).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1, 0, 0]
  rw [star_trivial, viscousBurgersHJEllipticMatrix_quadForm] at hnn
  change 0 ≤ (0 + 0) ^ 2 / βY + 1 ^ 2 * ν ^ 2 / (βu + lam) at hnn
  norm_num at hnn
  linarith [div_neg_of_pos_of_neg (sq_pos_of_ne_zero hν) hneg]

/-- Nullspace classification for `burgersHJEllipticTensor` ($\nu = 0$, $\beta_Y > 0$):
$C : \mathbb{A} C = 0 \iff C_{00} + C_{11} = 0$. -/
theorem burgersHJEllipticTensor_doubleContraction_eq_zero_iff {βY : ℝ} (hβY : 0 < βY)
    (C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      C i j * burgersHJEllipticTensor βY i j k l * C k l) = 0 ↔ C 0 0 + C 1 1 = 0 := by
  rw [burgersHJEllipticTensor_doubleContraction, div_eq_zero_iff]
  constructor
  · rintro (hsq | h0)
    · exact sq_eq_zero_iff.mp hsq
    · exact False.elim (hβY.ne' h0)
  · intro hsum
    left
    simp [hsum]

/-- Nullspace classification for `viscousBurgersHJEllipticTensor` ($\nu \neq 0$, $\beta_Y > 0$,
$\beta_u + \lambda > 0$): $C : \mathbb{A} C = 0 \iff C_{00} + C_{11} = 0 \land C_{01} = 0$. -/
theorem viscousBurgersHJEllipticTensor_doubleContraction_eq_zero_iff {ν βY βu lam : ℝ}
    (hν : ν ≠ 0) (hβY : 0 < βY) (hden : 0 < βu + lam) (C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      C i j * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * C k l) = 0 ↔
      C 0 0 + C 1 1 = 0 ∧ C 0 1 = 0 := by
  rw [viscousBurgersHJEllipticTensor_doubleContraction]
  have h1 : 0 ≤ (C 0 0 + C 1 1) ^ 2 / βY := div_nonneg (sq_nonneg _) hβY.le
  have h2 : 0 ≤ (C 0 1) ^ 2 * ν ^ 2 / (βu + lam) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
  rw [add_eq_zero_iff_of_nonneg h1 h2, div_eq_zero_iff, div_eq_zero_iff]
  constructor
  · rintro ⟨hsq1 | h0, hmul | h0'⟩
    · have h01 : C 0 1 = 0 := by
        rcases mul_eq_zero.mp hmul with hc | hnu
        · exact sq_eq_zero_iff.mp hc
        · exact False.elim (hν (sq_eq_zero_iff.mp hnu))
      exact ⟨sq_eq_zero_iff.mp hsq1, h01⟩
    · exact False.elim (hden.ne' h0')
    · exact False.elim (hβY.ne' h0)
    · exact False.elim (hβY.ne' h0)
  · rintro ⟨hs, hc⟩
    exact ⟨Or.inl (by simp [hs]), Or.inl (by simp [hc])⟩

end EllipticityMatrix

/-! ### Acoustic matrix and rank-one null-direction classification -/

section AcousticMatrix

/-- Acoustic matrix $M_{ik}(n) = \sum_{j,\ell} \mathbb{A}_{ijk\ell} n_j n_\ell$ of the viscous
Burgers–HJ system along direction $n \in \mathbb{R}^2$. -/
def viscousBurgersHJAcousticMatrix (ν βY βu lam : ℝ) (n : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    ∑ j : Fin 2, ∑ l : Fin 2, viscousBurgersHJEllipticTensor ν βY βu lam i j k l * n j * n l
theorem viscousBurgersHJAcousticMatrix_def :
    viscousBurgersHJAcousticMatrix = fun ν βY βu lam n ↦
      Matrix.of fun i k ↦
        ∑ j : Fin 2, ∑ l : Fin 2, viscousBurgersHJEllipticTensor ν βY βu lam i j k l * n j * n l :=
  (rfl)
@[simp, grind =]
theorem viscousBurgersHJAcousticMatrix_apply (ν βY βu lam : ℝ) (n : Fin 2 → ℝ) (i k : Fin 2) :
    viscousBurgersHJAcousticMatrix ν βY βu lam n i k =
      ∑ j : Fin 2, ∑ l : Fin 2, viscousBurgersHJEllipticTensor ν βY βu lam i j k l * n j * n l :=
  (rfl)

/-- Acoustic matrix $M_{ik}(n) = \sum_{j,\ell} \mathbb{A}_{ijk\ell} n_j n_\ell$ of the inviscid
Burgers–HJ system ($\nu = 0$ specialization). -/
def burgersHJAcousticMatrix (βY : ℝ) (n : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    ∑ j : Fin 2, ∑ l : Fin 2, burgersHJEllipticTensor βY i j k l * n j * n l
theorem burgersHJAcousticMatrix_def :
    burgersHJAcousticMatrix = fun βY n ↦
      Matrix.of fun i k ↦
        ∑ j : Fin 2, ∑ l : Fin 2, burgersHJEllipticTensor βY i j k l * n j * n l := (rfl)
@[simp, grind =]
theorem burgersHJAcousticMatrix_apply (βY : ℝ) (n : Fin 2 → ℝ) (i k : Fin 2) :
    burgersHJAcousticMatrix βY n i k =
      ∑ j : Fin 2, ∑ l : Fin 2, burgersHJEllipticTensor βY i j k l * n j * n l := (rfl)

/-- Specialization of `viscousBurgersHJAcousticMatrix` at $\nu = 0$ equals
`burgersHJAcousticMatrix`. -/
@[simp]
theorem viscousBurgersHJAcousticMatrix_zero_nu (βY βu lam : ℝ) (n : Fin 2 → ℝ) :
    viscousBurgersHJAcousticMatrix 0 βY βu lam n = burgersHJAcousticMatrix βY n := by
  ext i k; simp

/-- **Rank-one formula for the inviscid acoustic matrix**: $M_{ik}(n) = n_i n_k / \beta_Y$
(correcting the $n_i n_j$ index misprint on line 410 of `main.tex`). -/
theorem burgersHJAcousticMatrix_eq_rankOne (βY : ℝ) (n : Fin 2 → ℝ) :
    burgersHJAcousticMatrix βY n = Matrix.of fun i k ↦ n i * n k / βY := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_two, burgersHJAcousticMatrix_apply, burgersHJEllipticTensor_apply] <;> ring

/-- Determinant of the inviscid acoustic matrix vanishes identically for every direction $n$. -/
@[simp]
theorem det_burgersHJAcousticMatrix (βY : ℝ) (n : Fin 2 → ℝ) :
    (burgersHJAcousticMatrix βY n).det = 0 := by
  rw [burgersHJAcousticMatrix_eq_rankOne, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- **Determinant of the viscous acoustic matrix**: $\det M(n) = \nu^2 n_1^4 / (\beta_Y (\beta_u
+ \lambda))$ whenever $\beta_Y \neq 0$ and $\beta_u + \lambda \neq 0$. -/
theorem det_viscousBurgersHJAcousticMatrix {ν βY βu lam : ℝ} (hβY : βY ≠ 0) (hden : βu + lam ≠ 0)
    (n : Fin 2 → ℝ) :
    (viscousBurgersHJAcousticMatrix ν βY βu lam n).det =
      ν ^ 2 * (n 1) ^ 4 / (βY * (βu + lam)) := by
  rw [Matrix.det_fin_two]
  simp only [viscousBurgersHJAcousticMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    viscousBurgersHJEllipticTensor_apply, Fin.reduceEq, and_self, ↓reduceIte, and_false, false_and,
    add_zero, zero_add, zero_mul, and_true, true_and]
  field_simp [hβY, hden]
  ring

/-- Vanishing characterization for the viscous acoustic determinant ($\nu \neq 0$):
$\det M(n) = 0 \iff n_1 = 0$ (i.e., $n$ is proportional to $(1, 0)$). -/
theorem det_viscousBurgersHJAcousticMatrix_eq_zero_iff {ν βY βu lam : ℝ} (hν : ν ≠ 0)
    (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) (n : Fin 2 → ℝ) :
    (viscousBurgersHJAcousticMatrix ν βY βu lam n).det = 0 ↔ n 1 = 0 := by
  rw [det_viscousBurgersHJAcousticMatrix hβY hden n, div_eq_zero_iff]
  constructor
  · rintro (hmul | hden0)
    · rcases mul_eq_zero.mp hmul with hnu | hn1
      · exact False.elim (hν (sq_eq_zero_iff.mp hnu))
      · exact (pow_eq_zero_iff (by norm_num)).mp hn1
    · exact False.elim (mul_ne_zero hβY hden hden0)
  · intro hn1
    left
    simp [hn1]

/-- **Rank-one double contraction equals acoustic quadratic form**: for $C_{ij} = a_i n_j$,
$(a \otimes n) : \mathbb{A} (a \otimes n) = a^\top M(n) a$. -/
theorem rankOne_doubleContraction_eq_acoustic (ν βY βu lam : ℝ) (a n : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (a i * n j) * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * (a k * n l)) =
      a ⬝ᵥ (viscousBurgersHJAcousticMatrix ν βY βu lam n *ᵥ a) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    viscousBurgersHJAcousticMatrix_apply, viscousBurgersHJEllipticTensor_apply, Fin.reduceEq,
    and_self, ↓reduceIte, and_false, false_and, add_zero, zero_add, mul_zero, zero_mul]
  ring

/-- Inviscid specialization of `rankOne_doubleContraction_eq_acoustic`. -/
theorem burgersHJ_rankOne_doubleContraction_eq_acoustic (βY : ℝ) (a n : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (a i * n j) * burgersHJEllipticTensor βY i j k l * (a k * n l)) =
      a ⬝ᵥ (burgersHJAcousticMatrix βY n *ᵥ a) := by
  simpa using rankOne_doubleContraction_eq_acoustic 0 βY 0 0 a n

/-- **Inviscid loss of ellipticity along every nonzero direction** ($\nu = 0$): for any
$n \neq 0$, the explicit nonzero amplitude $a = (n_1, -n_0)$ satisfies $(a \otimes n) :
\mathbb{A}(a \otimes n) = 0$. -/
theorem burgersHJEllipticTensor_loss_of_ellipticity (βY : ℝ) {n : Fin 2 → ℝ} (hn : n ≠ 0) :
    ∃ a : Fin 2 → ℝ, a ≠ 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        (a i * n j) * burgersHJEllipticTensor βY i j k l * (a k * n l)) = 0 := by
  refine ⟨![n 1, -n 0], fun ha ↦ hn (funext fun i ↦ ?_), ?_⟩
  · have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    fin_cases i
    · change n 0 = 0; linarith
    · exact h0
  · rw [burgersHJEllipticTensor_doubleContraction]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : n 1 * n 0 + (-n 0) * n 1 = 0 := by ring
    rw [hsum, sq, zero_mul, zero_div]

/-- Specialization of `burgersHJEllipticTensor_loss_of_ellipticity` to unit normals
$n_0^2 + n_1^2 = 1$. -/
theorem burgersHJEllipticTensor_loss_of_ellipticity_unit (βY : ℝ) {n : Fin 2 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    ∃ a : Fin 2 → ℝ, a ≠ 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        (a i * n j) * burgersHJEllipticTensor βY i j k l * (a k * n l)) = 0 :=
  burgersHJEllipticTensor_loss_of_ellipticity βY fun h0 ↦ by simp [h0] at hn

/-- **Viscous rank-one null-mode classification** ($\nu \neq 0$, $\beta_Y > 0$, $\beta_u +
\lambda > 0$): for any genuinely rank-one matrix $a \otimes n$ ($a \neq 0$, $n \neq 0$),
$(a \otimes n) : \mathbb{A}(a \otimes n) = 0 \iff n_1 = 0 \land a_0 = 0$. -/
theorem viscousBurgersHJEllipticTensor_rankOne_eq_zero_iff {ν βY βu lam : ℝ} (hν : ν ≠ 0)
    (hβY : 0 < βY) (hden : 0 < βu + lam) {a n : Fin 2 → ℝ} (ha : a ≠ 0) (hn : n ≠ 0) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (a i * n j) * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * (a k * n l)) = 0 ↔
      n 1 = 0 ∧ a 0 = 0 := by
  rw [viscousBurgersHJEllipticTensor_doubleContraction_eq_zero_iff hν hβY hden
    (fun i j ↦ a i * n j)]
  constructor
  · rintro ⟨hdot, h01⟩
    rcases mul_eq_zero.mp h01 with ha0 | hn1
    · have ha1 : a 1 ≠ 0 := fun ha1 ↦ ha (funext fun i ↦ by fin_cases i <;> assumption)
      have hmul : a 1 * n 1 = 0 := by simpa [ha0] using hdot
      exact ⟨(mul_eq_zero.mp hmul).resolve_left ha1, ha0⟩
    · have hn0 : n 0 ≠ 0 := fun hn0 ↦ hn (funext fun i ↦ by fin_cases i <;> assumption)
      have hmul : a 0 * n 0 = 0 := by simpa [hn1] using hdot
      exact ⟨hn1, (mul_eq_zero.mp hmul).resolve_right hn0⟩
  · rintro ⟨hn1, ha0⟩
    simp [hn1, ha0]

/-- **Viscous unit-normal null-mode classification** ($\nu \neq 0$, $\beta_Y > 0$, $\beta_u +
\lambda > 0$): for $a \neq 0$ and unit normal $n_0^2 + n_1^2 = 1$, $(a \otimes n) : \mathbb{A}(a
\otimes n) = 0 \iff (n = (1, 0) \lor n = (-1, 0)) \land a_0 = 0$, so ellipticity is lost only
along the temporal normal $\pm (1, 0)$ with amplitude $(0, a_1)$. -/
theorem viscousBurgersHJEllipticTensor_rankOne_eq_zero_unit_iff {ν βY βu lam : ℝ} (hν : ν ≠ 0)
    (hβY : 0 < βY) (hden : 0 < βu + lam) {a n : Fin 2 → ℝ} (ha : a ≠ 0)
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (a i * n j) * viscousBurgersHJEllipticTensor ν βY βu lam i j k l * (a k * n l)) = 0 ↔
      (n = ![1, 0] ∨ n = ![-1, 0]) ∧ a 0 = 0 := by
  have hn_ne : n ≠ 0 := fun h0 ↦ by simp [h0] at hn
  rw [viscousBurgersHJEllipticTensor_rankOne_eq_zero_iff hν hβY hden ha hn_ne]
  constructor
  · rintro ⟨hn1, ha0⟩
    have hsq : n 0 ^ 2 = 1 := by linarith [show n 1 ^ 2 = 0 by simp [hn1]]
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · refine ⟨Or.inl (funext fun i ↦ ?_), ha0⟩
      fin_cases i <;> simp [h0, hn1]
    · refine ⟨Or.inr (funext fun i ↦ ?_), ha0⟩
      fin_cases i <;> simp [h0, hn1]
  · rintro ⟨rfl | rfl, ha0⟩ <;> simp [ha0]

/-- Direct verification that $(0, a_2) \otimes (1, 0)$ lies in the double-contraction kernel for
all parameter values. -/
theorem viscousBurgersHJEllipticTensor_rankOne_null_axis (ν βY βu lam a₂ : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      (![0, a₂] i * ![1, 0] j) * viscousBurgersHJEllipticTensor ν βY βu lam i j k l *
        (![0, a₂] k * ![1, 0] l)) = 0 := by
  rw [viscousBurgersHJEllipticTensor_doubleContraction]
  simp

end AcousticMatrix

/-! ### Connection to the concrete dual solution witness -/

section WitnessEllipticity

private lemma partialT_hjWitnessDualLam_ell (x t : ℝ) :
    partialT hjWitnessDualLam x t = -(1 / 4 : ℝ) * (1 - x) := by
  simp only [partialT_apply, hjWitnessDualLam_apply]
  exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul
    ((1 / 4 : ℝ) * (1 - x))).congr_deriv (by ring)).deriv

private lemma partialX_hjWitnessDualLam_ell (x t : ℝ) :
    partialX hjWitnessDualLam x t = -(1 / 4 : ℝ) * (1 - t) := by
  simp only [partialX_apply, hjWitnessDualLam_apply]
  exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul
    (1 / 4 : ℝ)).mul_const (1 - t)).congr_deriv (by ring)).deriv

private lemma partialT_hjWitnessDualGam_ell (x t : ℝ) :
    partialT hjWitnessDualGam x t = -(1 / 2 : ℝ) * (1 - x) := by
  simp only [partialT_apply, hjWitnessDualGam_apply]
  exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul
    ((1 / 2 : ℝ) * (1 - x))).congr_deriv (by ring)).deriv

private lemma partialX_hjWitnessDualGam_ell (x t : ℝ) :
    partialX hjWitnessDualGam x t = -(1 / 2 : ℝ) * (1 - t) := by
  simp only [partialX_apply, hjWitnessDualGam_apply]
  exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul
    (1 / 2 : ℝ)).mul_const (1 - t)).congr_deriv (by ring)).deriv

/-- On $[0, 1] \times [0, 1]$, the concrete dual 1-jet `burgersHJDualJet hjWitnessDualLam
hjWitnessDualGam` lies strictly inside the conservative ball of radius $\beta_u = 2$. -/
theorem hjWitness_dualJet_norm_lt :
    ∀ p ∈ spaceTimeClosedRect 0 1 1,
      ‖burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p‖ < 2 := by
  intro p hp
  rw [mem_spaceTimeClosedRect] at hp
  have hsq_lt : ‖burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p‖ ^ 2 < 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_six, Fin.isValue, Real.norm_eq_abs, sq_abs]
    change (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 0) ^ 2 +
      (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 1) ^ 2 +
      (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 2) ^ 2 +
      (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 3) ^ 2 +
      (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 4) ^ 2 +
      (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p 5) ^ 2 < 2 ^ 2
    rw [burgersHJDualJet_zero, burgersHJDualJet_one, burgersHJDualJet_two,
      burgersHJDualJet_three, burgersHJDualJet_four, burgersHJDualJet_five,
      hjWitnessDualLam_apply, hjWitnessDualGam_apply, partialT_hjWitnessDualLam_ell,
      partialX_hjWitnessDualLam_ell, partialT_hjWitnessDualGam_ell,
      partialX_hjWitnessDualGam_ell]
    have hx0 : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2
    have hx1 : 1 - p.1 ≤ 1 := by linarith [hp.1.1]
    have ht0 : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2
    have ht1 : 1 - p.2 ≤ 1 := by linarith [hp.2.1]
    have hxsq : (1 - p.1) ^ 2 ≤ 1 := by nlinarith
    have htsq : (1 - p.2) ^ 2 ≤ 1 := by nlinarith
    have hprod : ((1 - p.1) * (1 - p.2)) ^ 2 ≤ 1 := by
      have h01 : 0 ≤ (1 - p.1) * (1 - p.2) := mul_nonneg hx0 ht0
      have hle1 : (1 - p.1) * (1 - p.2) ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  nlinarith [norm_nonneg (burgersHJDualJet hjWitnessDualLam hjWitnessDualGam p)]

/-- On $[0, 1] \times [0, 1]$ with $\beta_Y = \beta_u = 2$, the viscous ellipticity matrix
`viscousBurgersHJEllipticMatrix ν 2 2 (hjWitnessDualLam p)` is positive semi-definite for every
$\nu \in \mathbb{R}$. -/
theorem hjWitness_ellipticMatrix_posSemidef :
    ∀ ν : ℝ, ∀ p ∈ spaceTimeClosedRect 0 1 1,
      (viscousBurgersHJEllipticMatrix ν 2 2 (hjWitnessDualLam p)).PosSemidef :=
  fun _ p hp ↦
    posSemidef_viscousBurgersHJEllipticMatrix_burgersHJDualJet (by norm_num)
      (hjWitness_dualJet_norm_lt p hp)

end WitnessEllipticity

end Papers.arxiv_2401_08814
