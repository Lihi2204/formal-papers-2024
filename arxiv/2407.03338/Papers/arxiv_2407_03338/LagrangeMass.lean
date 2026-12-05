module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_03338.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nodal $P_1$ Lagrange Basis and Discontinuous Galerkin Mass Matrices (`arXiv:2407.03338v1`)

Local nodal $P_1$ Lagrange interpolating polynomials, cell interpolants, exact `intervalIntegral`
mass and stiffness identities, and global block-diagonal periodic and Dirichlet DG mass matrices
for Adi Ditkowski, Anne Le Blanc, and Chi-Wang Shu, *Error Inhibiting Methods for Finite Elements*
(`arXiv:2407.03338v1`).

## Main declarations

* Local $P_1$ Lagrange basis and cell reconstruction:
  `Papers.arxiv_2407_03338.dgLagrangeMinus`, `Papers.arxiv_2407_03338.dgLagrangePlus`,
  `Papers.arxiv_2407_03338.dgLagrangeBasis`, `Papers.arxiv_2407_03338.dgCellInterp`,
  `Papers.arxiv_2407_03338.dgLagrangeBasis_eval_node`,
  `Papers.arxiv_2407_03338.dgLagrangeBasis_traces`,
  `Papers.arxiv_2407_03338.deriv_dgCellInterp`.
* Cell and global DG mass matrices:
  `Papers.arxiv_2407_03338.bfdCellMass`, `Papers.arxiv_2407_03338.bfdCellMassInv`,
  `Papers.arxiv_2407_03338.bfdCellMass_posDef`,
  `Papers.arxiv_2407_03338.forall_dotProduct_bfdCellMass_eq_iff`,
  `Papers.arxiv_2407_03338.intervalIntegral_dgLagrangeBasis_mul`,
  `Papers.arxiv_2407_03338.intervalIntegral_dgCellInterp_mul`,
  `Papers.arxiv_2407_03338.intervalIntegral_deriv_dgCellInterp_mul`,
  `Papers.arxiv_2407_03338.bfdPeriodicMass`, `Papers.arxiv_2407_03338.bfdPeriodicMass_posDef`,
  `Papers.arxiv_2407_03338.bfdDirichletMass`, `Papers.arxiv_2407_03338.bfdDirichletMass_posDef`.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`):
  - Section 2.2 (`\label{nodal_u_v_def}`, lines 772–802): nodal $P_1$ Lagrange basis,
    boundary traces, and local mass/stiffness integrals.
  - Section 2.3.2 (lines 1246–1273): Dirichlet cell mass matrix and block-diagonal mass structure.

## Formalization Notes

None.
-/

public section

open Set Matrix

namespace Papers.arxiv_2407_03338

section NodalLagrangeAndMass

/-- Left nodal Lagrange interpolating polynomial `φ_{j - 1/4}(x) = -(2 / h) * (x - (x_j + h / 4))`
on cell `I_j = [x_j - h / 2, x_j + h / 2]`. -/
noncomputable def dgLagrangeMinus (x_j h x : ℝ) : ℝ := -(2 / h) * (x - (x_j + h / 4))

theorem dgLagrangeMinus_def (x_j h x : ℝ) :
    dgLagrangeMinus x_j h x = -(2 / h) * (x - (x_j + h / 4)) := by rfl

@[simp, grind =]
theorem dgLagrangeMinus_apply (x_j h x : ℝ) :
    dgLagrangeMinus x_j h x = -(2 / h) * (x - (x_j + h / 4)) := by rfl

/-- Right nodal Lagrange interpolating polynomial `φ_{j + 1/4}(x) = (2 / h) * (x - (x_j - h / 4))`
on cell `I_j = [x_j - h / 2, x_j + h / 2]`. -/
noncomputable def dgLagrangePlus (x_j h x : ℝ) : ℝ := (2 / h) * (x - (x_j - h / 4))

theorem dgLagrangePlus_def (x_j h x : ℝ) :
    dgLagrangePlus x_j h x = (2 / h) * (x - (x_j - h / 4)) := by rfl

@[simp, grind =]
theorem dgLagrangePlus_apply (x_j h x : ℝ) :
    dgLagrangePlus x_j h x = (2 / h) * (x - (x_j - h / 4)) := by rfl

/-- Indexed local `P_1` Lagrange basis on cell `I_j` (`r = 0` for `φ_{j - 1/4}`, `r = 1` for
`φ_{j + 1/4}`). -/
noncomputable def dgLagrangeBasis (x_j h : ℝ) (r : Fin 2) (x : ℝ) : ℝ :=
  if r = 0 then dgLagrangeMinus x_j h x else dgLagrangePlus x_j h x

theorem dgLagrangeBasis_def (x_j h : ℝ) (r : Fin 2) (x : ℝ) :
    dgLagrangeBasis x_j h r x =
      if r = 0 then dgLagrangeMinus x_j h x else dgLagrangePlus x_j h x := by rfl

@[simp, grind =]
theorem dgLagrangeBasis_zero (x_j h x : ℝ) :
    dgLagrangeBasis x_j h 0 x = dgLagrangeMinus x_j h x := by rfl

@[simp, grind =]
theorem dgLagrangeBasis_one (x_j h x : ℝ) :
    dgLagrangeBasis x_j h 1 x = dgLagrangePlus x_j h x := by rfl

/-- Cardinal interpolation property of `dgLagrangeBasis` at the block nodes `x_j ∓ h / 4`. -/
theorem dgLagrangeBasis_eval_node {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) (r s : Fin 2) :
    dgLagrangeBasis x_j h r (x_j + (if s = 0 then -h / 4 else h / 4)) =
      if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, dgLagrangeBasis_zero, dgLagrangeBasis_one,
      dgLagrangeMinus_apply, dgLagrangePlus_apply, ↓reduceIte, one_ne_zero, zero_ne_one] <;>
    field_simp [hh] <;> ring

/-- Partition of unity `φ_{j - 1/4}(x) + φ_{j + 1/4}(x) = 1` for `h ≠ 0`. -/
theorem dgLagrangeMinus_add_dgLagrangePlus {h : ℝ} (hh : h ≠ 0) (x_j x : ℝ) :
    dgLagrangeMinus x_j h x + dgLagrangePlus x_j h x = 1 := by
  simp only [dgLagrangeMinus_apply, dgLagrangePlus_apply]; field_simp [hh]; ring

/-- Boundary traces of `dgLagrangeBasis` at `x_j - h / 2` and `x_j + h / 2`. -/
theorem dgLagrangeBasis_traces {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) :
    dgLagrangeMinus x_j h (x_j - h / 2) = 3 / 2 ∧
      dgLagrangePlus x_j h (x_j - h / 2) = -1 / 2 ∧
      dgLagrangeMinus x_j h (x_j + h / 2) = -1 / 2 ∧
      dgLagrangePlus x_j h (x_j + h / 2) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dgLagrangeMinus_apply, dgLagrangePlus_apply] <;>
    field_simp [hh] <;> ring

private lemma hasDerivAt_dgLagrangeMinus (x_j h x : ℝ) :
    HasDerivAt (dgLagrangeMinus x_j h) (-(2 / h)) x := by
  have heq : dgLagrangeMinus x_j h = fun ξ ↦ -(2 / h) * (ξ - (x_j + h / 4)) := by rfl
  rw [heq]
  simpa [mul_one] using ((hasDerivAt_id x).sub_const (x_j + h / 4)).const_mul (-(2 / h))

private lemma hasDerivAt_dgLagrangePlus (x_j h x : ℝ) :
    HasDerivAt (dgLagrangePlus x_j h) (2 / h) x := by
  have heq : dgLagrangePlus x_j h = fun ξ ↦ (2 / h) * (ξ - (x_j - h / 4)) := by rfl
  rw [heq]
  simpa [mul_one] using ((hasDerivAt_id x).sub_const (x_j - h / 4)).const_mul (2 / h)

@[simp, grind =]
theorem deriv_dgLagrangeMinus (x_j h x : ℝ) : deriv (dgLagrangeMinus x_j h) x = -(2 / h) :=
  (hasDerivAt_dgLagrangeMinus x_j h x).deriv

@[simp, grind =]
theorem deriv_dgLagrangePlus (x_j h x : ℝ) : deriv (dgLagrangePlus x_j h) x = 2 / h :=
  (hasDerivAt_dgLagrangePlus x_j h x).deriv

@[simp, grind =]
theorem deriv_dgLagrangeBasis (x_j h : ℝ) (r : Fin 2) (x : ℝ) :
    deriv (dgLagrangeBasis x_j h r) x = if r = 0 then -(2 / h) else 2 / h := by
  rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
  · rw [show dgLagrangeBasis x_j h 0 = dgLagrangeMinus x_j h by ext; rfl]; simp
  · rw [show dgLagrangeBasis x_j h 1 = dgLagrangePlus x_j h by ext; rfl]; simp

/-- Local linear (`P_1`) nodal interpolant `u_{j-1/4} φ_{j-1/4}(x) + u_{j+1/4} φ_{j+1/4}(x)` on
cell `I_j`. -/
noncomputable def dgCellInterp (x_j h : ℝ) (u_loc : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  u_loc 0 * dgLagrangeBasis x_j h 0 x + u_loc 1 * dgLagrangeBasis x_j h 1 x

theorem dgCellInterp_def (x_j h : ℝ) (u_loc : Fin 2 → ℝ) (x : ℝ) :
    dgCellInterp x_j h u_loc x =
      u_loc 0 * dgLagrangeBasis x_j h 0 x + u_loc 1 * dgLagrangeBasis x_j h 1 x := by rfl

@[simp, grind =]
theorem dgCellInterp_apply (x_j h : ℝ) (u_loc : Fin 2 → ℝ) (x : ℝ) :
    dgCellInterp x_j h u_loc x =
      u_loc 0 * dgLagrangeMinus x_j h x + u_loc 1 * dgLagrangePlus x_j h x := by rfl

/-- Constant spatial derivative `(2 / h) * (u_loc 1 - u_loc 0)` of `dgCellInterp`. -/
@[simp, grind =]
theorem deriv_dgCellInterp (x_j h : ℝ) (u_loc : Fin 2 → ℝ) (x : ℝ) :
    deriv (dgCellInterp x_j h u_loc) x = (2 / h) * (u_loc 1 - u_loc 0) := by
  have heq : dgCellInterp x_j h u_loc =
      fun ξ ↦ u_loc 0 * dgLagrangeMinus x_j h ξ + u_loc 1 * dgLagrangePlus x_j h ξ := by rfl
  rw [heq]
  have hd : HasDerivAt
      (fun ξ ↦ u_loc 0 * dgLagrangeMinus x_j h ξ + u_loc 1 * dgLagrangePlus x_j h ξ)
      ((2 / h) * (u_loc 1 - u_loc 0)) x := by
    convert ((hasDerivAt_dgLagrangeMinus x_j h x).const_mul (u_loc 0)).add
      ((hasDerivAt_dgLagrangePlus x_j h x).const_mul (u_loc 1)) using 1
    ring
  exact hd.deriv

theorem dgCellInterp_left {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) (u_loc : Fin 2 → ℝ) :
    dgCellInterp x_j h u_loc (x_j - h / 2) = (3 / 2) * u_loc 0 - (1 / 2) * u_loc 1 := by
  obtain ⟨h1, h2, -, -⟩ := dgLagrangeBasis_traces hh x_j
  rw [dgCellInterp_apply, h1, h2]; ring

theorem dgCellInterp_right {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) (u_loc : Fin 2 → ℝ) :
    dgCellInterp x_j h u_loc (x_j + h / 2) = -(1 / 2) * u_loc 0 + (3 / 2) * u_loc 1 := by
  obtain ⟨-, -, h3, h4⟩ := dgLagrangeBasis_traces hh x_j
  rw [dgCellInterp_apply, h3, h4]; ring

theorem dgCellInterp_shifted_left {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) (u_loc : Fin 2 → ℝ) :
    dgCellInterp (x_j + h) h u_loc (x_j + h / 2) = (3 / 2) * u_loc 0 - (1 / 2) * u_loc 1 := by
  rw [show x_j + h / 2 = (x_j + h) - h / 2 by ring, dgCellInterp_left hh]

theorem dgCellInterp_shifted_right {h : ℝ} (hh : h ≠ 0) (x_j : ℝ) (u_loc : Fin 2 → ℝ) :
    dgCellInterp (x_j - h) h u_loc (x_j - h / 2) = -(1 / 2) * u_loc 0 + (3 / 2) * u_loc 1 := by
  rw [show x_j - h / 2 = (x_j - h) + h / 2 by ring, dgCellInterp_right hh]

/-- Local `2 × 2` cell mass matrix `(h / 12) * [[7, -1], [-1, 7]]` of the nodal `P_1` basis. -/
noncomputable def bfdCellMass (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (h / 12) • Matrix.of ![![7, -1], ![-1, 7]]

theorem bfdCellMass_def (h : ℝ) :
    bfdCellMass h = (h / 12) • Matrix.of ![![7, -1], ![-1, 7]] := by rfl

@[simp, grind =]
theorem bfdCellMass_zero_zero (h : ℝ) : bfdCellMass h 0 0 = 7 * h / 12 := by
  simp [bfdCellMass]; ring

@[simp, grind =]
theorem bfdCellMass_zero_one (h : ℝ) : bfdCellMass h 0 1 = -h / 12 := by
  simp [bfdCellMass]; ring

@[simp, grind =]
theorem bfdCellMass_one_zero (h : ℝ) : bfdCellMass h 1 0 = -h / 12 := by
  simp [bfdCellMass]; ring

@[simp, grind =]
theorem bfdCellMass_one_one (h : ℝ) : bfdCellMass h 1 1 = 7 * h / 12 := by
  simp [bfdCellMass]; ring

/-- Inverse `(1 / (4 h)) * [[7, 1], [1, 7]]` of `bfdCellMass h`. -/
noncomputable def bfdCellMassInv (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * h)) • Matrix.of ![![7, 1], ![1, 7]]

theorem bfdCellMassInv_def (h : ℝ) :
    bfdCellMassInv h = (1 / (4 * h)) • Matrix.of ![![7, 1], ![1, 7]] := by rfl

@[simp, grind =]
theorem bfdCellMassInv_zero_zero (h : ℝ) : bfdCellMassInv h 0 0 = 7 / (4 * h) := by
  simp [bfdCellMassInv]; ring

@[simp, grind =]
theorem bfdCellMassInv_zero_one (h : ℝ) : bfdCellMassInv h 0 1 = 1 / (4 * h) := by
  simp [bfdCellMassInv]

@[simp, grind =]
theorem bfdCellMassInv_one_zero (h : ℝ) : bfdCellMassInv h 1 0 = 1 / (4 * h) := by
  simp [bfdCellMassInv]

@[simp, grind =]
theorem bfdCellMassInv_one_one (h : ℝ) : bfdCellMassInv h 1 1 = 7 / (4 * h) := by
  simp [bfdCellMassInv]; ring

@[simp, grind =]
theorem bfdCellMass_transpose (h : ℝ) : (bfdCellMass h).transpose = bfdCellMass h := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bfdCellMass_mul_bfdCellMassInv {h : ℝ} (hh : h ≠ 0) :
    bfdCellMass h * bfdCellMassInv h = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hh] <;> ring

theorem bfdCellMassInv_mul_bfdCellMass {h : ℝ} (hh : h ≠ 0) :
    bfdCellMassInv h * bfdCellMass h = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hh] <;> ring

/-- Equivalence `∀ v, v ⬝ᵥ (bfdCellMass h *ᵥ ut) = v ⬝ᵥ rhs ↔ ut = bfdCellMassInv h *ᵥ rhs`. -/
theorem forall_dotProduct_bfdCellMass_eq_iff {h : ℝ} (hh : h ≠ 0) (ut rhs : Fin 2 → ℝ) :
    (∀ v_loc : Fin 2 → ℝ, v_loc ⬝ᵥ (bfdCellMass h *ᵥ ut) = v_loc ⬝ᵥ rhs) ↔
      ut = bfdCellMassInv h *ᵥ rhs := by
  constructor
  · intro hall
    have hm : bfdCellMass h *ᵥ ut = rhs := by
      ext i; fin_cases i
      · simpa [dotProduct, Fin.sum_univ_two] using hall ![1, 0]
      · simpa [dotProduct, Fin.sum_univ_two] using hall ![0, 1]
    calc ut = (bfdCellMassInv h * bfdCellMass h) *ᵥ ut := by
          rw [bfdCellMassInv_mul_bfdCellMass hh, one_mulVec]
      _ = bfdCellMassInv h *ᵥ rhs := by rw [← mulVec_mulVec, hm]
  · rintro rfl v_loc
    rw [mulVec_mulVec, bfdCellMass_mul_bfdCellMassInv hh, one_mulVec]

/-- Strict positive definiteness of the local cell mass matrix `bfdCellMass h` for `0 < h`. -/
theorem bfdCellMass_posDef {h : ℝ} (hh : 0 < h) : (bfdCellMass h).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by simp [IsHermitian]) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (bfdCellMass h *ᵥ x) =
      (h / 12) * (6 * (x 0) ^ 2 + 6 * (x 1) ^ 2 + (x 0 - x 1) ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
      bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero, bfdCellMass_one_one]
    ring
  rw [hquad]
  have hsum_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
    by_contra! hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx; ext i; fin_cases i <;> assumption
  have hpos2 : 0 < 6 * (x 0) ^ 2 + 6 * (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  positivity

/-- Genuine `intervalIntegral` evaluation of the local `P_1` mass matrix entries on cell
`[x_j - h / 2, x_j + h / 2]`. -/
theorem intervalIntegral_dgLagrangeBasis_mul (x_j h : ℝ) (r s : Fin 2) :
    (∫ x in (x_j - h / 2)..(x_j + h / 2), dgLagrangeBasis x_j h r x * dgLagrangeBasis x_j h s x) =
      bfdCellMass h r s := by
  by_cases hh : h = 0
  · subst hh; fin_cases r <;> fin_cases s <;> simp
  · set σr : ℝ := if r = 0 then -1 else 1
    set σs : ℝ := if s = 0 then -1 else 1
    have hbasis : ∀ x : ℝ, dgLagrangeBasis x_j h r x * dgLagrangeBasis x_j h s x =
        (1 / 4 : ℝ) + ((σr + σs) / h) * (x - x_j) + (4 * σr * σs / h ^ 2) * (x - x_j) ^ 2 := by
      intro x; fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, dgLagrangeBasis_zero,
          dgLagrangeBasis_one, dgLagrangeMinus_apply, dgLagrangePlus_apply, σr, σs, ↓reduceIte,
          one_ne_zero] <;> field_simp [hh] <;> ring
    let F : ℝ → ℝ := fun x ↦
      (1 / 4 : ℝ) * (x - x_j) + ((σr + σs) / (2 * h)) * (x - x_j) ^ 2 +
        (4 * σr * σs / (3 * h ^ 2)) * (x - x_j) ^ 3
    have hderiv : ∀ x ∈ uIcc (x_j - h / 2) (x_j + h / 2),
        HasDerivAt F (dgLagrangeBasis x_j h r x * dgLagrangeBasis x_j h s x) x := fun x _ ↦ by
      rw [hbasis x]
      have hid : HasDerivAt (fun ξ ↦ ξ - x_j) 1 x := (hasDerivAt_id x).sub_const x_j
      convert ((hid.const_mul (1 / 4 : ℝ)).add ((hid.pow 2).const_mul ((σr + σs) / (2 * h)))).add
        ((hid.pow 3).const_mul (4 * σr * σs / (3 * h ^ 2))) using 1
      field_simp [hh]; ring
    have hint : IntervalIntegrable
        (fun x ↦ dgLagrangeBasis x_j h r x * dgLagrangeBasis x_j h s x)
        MeasureTheory.volume (x_j - h / 2) (x_j + h / 2) :=
      (by simp only [hbasis]; fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, F, σr, σs, ↓reduceIte, one_ne_zero,
        bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero,
        bfdCellMass_one_one] <;>
      field_simp [hh] <;> ring

/-- Local `L^2` inner product of two `P_1` cell interpolants equals
`u_loc ⬝ᵥ (bfdCellMass h *ᵥ v_loc)`. -/
theorem intervalIntegral_dgCellInterp_mul (x_j h : ℝ) (u_loc v_loc : Fin 2 → ℝ) :
    (∫ x in (x_j - h / 2)..(x_j + h / 2),
        dgCellInterp x_j h u_loc x * dgCellInterp x_j h v_loc x) =
      u_loc ⬝ᵥ (bfdCellMass h *ᵥ v_loc) := by
  have hint_b : ∀ r s : Fin 2, IntervalIntegrable
      (fun x ↦ (u_loc r * v_loc s) * (dgLagrangeBasis x_j h r x * dgLagrangeBasis x_j h s x))
      MeasureTheory.volume (x_j - h / 2) (x_j + h / 2) := fun r s ↦
    (by fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, dgLagrangeBasis_zero,
        dgLagrangeBasis_one, dgLagrangeMinus_apply, dgLagrangePlus_apply] <;>
      fun_prop : Continuous _).intervalIntegrable _ _
  have hexp : (fun x ↦ dgCellInterp x_j h u_loc x * dgCellInterp x_j h v_loc x) =
      fun x ↦ ((u_loc 0 * v_loc 0) * (dgLagrangeBasis x_j h 0 x * dgLagrangeBasis x_j h 0 x) +
        (u_loc 0 * v_loc 1) * (dgLagrangeBasis x_j h 0 x * dgLagrangeBasis x_j h 1 x)) +
        ((u_loc 1 * v_loc 0) * (dgLagrangeBasis x_j h 1 x * dgLagrangeBasis x_j h 0 x) +
        (u_loc 1 * v_loc 1) * (dgLagrangeBasis x_j h 1 x * dgLagrangeBasis x_j h 1 x)) := by
    ext x; simp only [dgCellInterp_apply, dgLagrangeBasis_zero, dgLagrangeBasis_one]; ring
  rw [hexp,
    intervalIntegral.integral_add ((hint_b 0 0).add (hint_b 0 1)) ((hint_b 1 0).add (hint_b 1 1)),
    intervalIntegral.integral_add (hint_b 0 0) (hint_b 0 1),
    intervalIntegral.integral_add (hint_b 1 0) (hint_b 1 1)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral_dgLagrangeBasis_mul,
    dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue]
  ring

/-- Local stiffness integral
`∫_{I_j} u_x v_x dx = (4 / h) * (u_loc 1 - u_loc 0) * (v_loc 1 - v_loc 0)`. -/
theorem intervalIntegral_deriv_dgCellInterp_mul {h : ℝ} (hh : h ≠ 0)
    (x_j : ℝ) (u_loc v_loc : Fin 2 → ℝ) :
    (∫ x in (x_j - h / 2)..(x_j + h / 2),
        deriv (dgCellInterp x_j h u_loc) x * deriv (dgCellInterp x_j h v_loc) x) =
      (4 / h) * (u_loc 1 - u_loc 0) * (v_loc 1 - v_loc 0) := by
  simp only [deriv_dgCellInterp, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hh]; ring

/-- Global `2N × 2N` block-diagonal periodic DG mass matrix with `bfdCellMass h` on each cell. -/
noncomputable def bfdPeriodicMass (N : ℕ) (h : ℝ) :
    Matrix (ZMod N × Fin 2) (ZMod N × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0

theorem bfdPeriodicMass_def (N : ℕ) (h : ℝ) :
    bfdPeriodicMass N h =
      Matrix.of fun p q ↦ if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0 := by rfl

@[simp, grind =]
theorem bfdPeriodicMass_apply (N : ℕ) (h : ℝ) (p q : ZMod N × Fin 2) :
    bfdPeriodicMass N h p q = if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0 := by rfl

theorem bfdPeriodicMass_mulVec {N : ℕ} [NeZero N] (h : ℝ)
    (v : ZMod N × Fin 2 → ℝ) (j : ZMod N) (r : Fin 2) :
    (bfdPeriodicMass N h *ᵥ v) (j, r) = (bfdCellMass h *ᵥ (fun s ↦ v (j, s))) r := by
  simp only [bfdPeriodicMass_apply, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

theorem bfdPeriodicMass_dotProduct_mulVec {N : ℕ} [NeZero N] (h : ℝ)
    (u v : ZMod N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdPeriodicMass N h *ᵥ v) =
      ∑ j : ZMod N, (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (fun s ↦ v (j, s))) := by
  simp only [dotProduct, Fintype.sum_prod_type, bfdPeriodicMass_mulVec]

/-- Global periodic DG mass bilinear form equals the sum over all `N` cells of the local `L^2`
integrals of the `P_1` cell reconstructions. -/
theorem dotProduct_bfdPeriodicMass_mulVec_eq_sum_integral {N : ℕ} [NeZero N] (h : ℝ)
    (u v : ZMod N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdPeriodicMass N h *ᵥ v) =
      ∑ j : ZMod N,
        ∫ x in (bfdCellCenter h j.val - h / 2)..(bfdCellCenter h j.val + h / 2),
          dgCellInterp (bfdCellCenter h j.val) h (fun r ↦ u (j, r)) x *
            dgCellInterp (bfdCellCenter h j.val) h (fun s ↦ v (j, s)) x := by
  rw [bfdPeriodicMass_dotProduct_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral_dgCellInterp_mul _ _ _ _).symm

@[simp, grind =]
theorem bfdPeriodicMass_transpose (N : ℕ) (h : ℝ) :
    (bfdPeriodicMass N h).transpose = bfdPeriodicMass N h := by
  ext ⟨j, r⟩ ⟨k, s⟩
  simp only [transpose_apply, bfdPeriodicMass_apply]
  by_cases hjk : k = j
  · subst hjk
    simpa [transpose_apply] using congr_fun (congr_fun (bfdCellMass_transpose h) r) s
  · simp [hjk, Ne.symm hjk]

/-- Strict positive definiteness of `bfdPeriodicMass N h` for `[NeZero N]` and `0 < h`. -/
theorem bfdPeriodicMass_posDef (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (bfdPeriodicMass N h).PosDef := by
  have hcell := bfdCellMass_posDef hh
  refine PosDef.of_dotProduct_mulVec_pos (by simp [IsHermitian]) fun x hx ↦ ?_
  rw [star_trivial, bfdPeriodicMass_dotProduct_mulVec]
  obtain ⟨⟨j₀, r₀⟩, hxr⟩ : ∃ p : ZMod N × Fin 2, x p ≠ 0 := by
    by_contra! hall; exact hx (funext hall)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simpa [star_trivial] using hcell.posSemidef.dotProduct_mulVec_nonneg (fun r ↦ x (j, r))
  · simpa [star_trivial] using
      hcell.dotProduct_mulVec_pos (x := fun r ↦ x (j₀, r)) (fun h0 ↦ hxr (congr_fun h0 r₀))

/-- Global `2N × 2N` block-diagonal Dirichlet DG mass matrix on `Fin N × Fin 2` with `bfdCellMass h`
on each cell. -/
noncomputable def bfdDirichletMass (N : ℕ) (h : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0

theorem bfdDirichletMass_def (N : ℕ) (h : ℝ) :
    bfdDirichletMass N h =
      Matrix.of fun p q ↦ if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0 := by rfl

@[simp, grind =]
theorem bfdDirichletMass_apply (N : ℕ) (h : ℝ) (p q : Fin N × Fin 2) :
    bfdDirichletMass N h p q = if p.1 = q.1 then bfdCellMass h p.2 q.2 else 0 := by rfl

theorem bfdDirichletMass_mulVec {N : ℕ} (h : ℝ)
    (v : Fin N × Fin 2 → ℝ) (j : Fin N) (r : Fin 2) :
    (bfdDirichletMass N h *ᵥ v) (j, r) = (bfdCellMass h *ᵥ (fun s ↦ v (j, s))) r := by
  simp only [bfdDirichletMass_apply, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

theorem bfdDirichletMass_dotProduct_mulVec {N : ℕ} (h : ℝ)
    (u v : Fin N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdDirichletMass N h *ᵥ v) =
      ∑ j : Fin N, (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (fun s ↦ v (j, s))) := by
  simp only [dotProduct, Fintype.sum_prod_type, bfdDirichletMass_mulVec]

@[simp, grind =]
theorem bfdDirichletMass_transpose (N : ℕ) (h : ℝ) :
    (bfdDirichletMass N h).transpose = bfdDirichletMass N h := by
  ext ⟨j, r⟩ ⟨k, s⟩
  simp only [transpose_apply, bfdDirichletMass_apply]
  by_cases hjk : k = j
  · subst hjk
    simpa [transpose_apply] using congr_fun (congr_fun (bfdCellMass_transpose h) r) s
  · simp [hjk, Ne.symm hjk]

/-- Strict positive definiteness of `bfdDirichletMass N h` for `0 < h`. -/
theorem bfdDirichletMass_posDef (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (bfdDirichletMass N h).PosDef := by
  have hcell := bfdCellMass_posDef hh
  refine PosDef.of_dotProduct_mulVec_pos (by simp [IsHermitian]) fun x hx ↦ ?_
  rw [star_trivial, bfdDirichletMass_dotProduct_mulVec]
  obtain ⟨⟨j₀, r₀⟩, hxr⟩ : ∃ p : Fin N × Fin 2, x p ≠ 0 := by
    by_contra! hall; exact hx (funext hall)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simpa [star_trivial] using hcell.posSemidef.dotProduct_mulVec_nonneg (fun r ↦ x (j, r))
  · simpa [star_trivial] using
      hcell.dotProduct_mulVec_pos (x := fun r ↦ x (j₀, r)) (fun h0 ↦ hxr (congr_fun h0 r₀))

end NodalLagrangeAndMass

end Papers.arxiv_2407_03338
