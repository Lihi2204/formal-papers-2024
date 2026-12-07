module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shahabi, Reza Ghiassi, "A Numerical
   Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean
   Models", arXiv:2408.00990 (v1), https://arxiv.org/abs/2408.00990v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Double-Sweep Momentum–Elevation Coupling for 3D Hydrostatic Ocean Columns

This module formalizes under standard Lean axioms the vertical water-column discretization,
recursive double-sweep decomposition, sign and invertibility analysis, source-discrepancy
counterexamples, and linear $O(n_k)$ per-column operation complexity for the semi-implicit
three-dimensional hydrostatic primitive equation solver of Shahabi and Ghiassi
(`arXiv:2408.00990v1`).

Along each vertical water-column face of $n_k$ layers (`Fin nk`, ordered top-to-bottom from free
surface `k.1 = 0` to bed `k.1 + 1 = nk`, with horizontal layer interfaces `Fin (nk + 1)`), the
semi-implicit horizontal momentum equations treat the barotropic free-surface gradient and vertical
eddy viscosity implicitly while grouping advection, Coriolis, horizontal viscosity, and prescribed
wind and bed shear stresses into explicit column forcing.

## Main declarations

- **Discretization & tridiagonal matrix**: `colUpperShearFlux`, `colLowerShearFlux`,
  `colLayerMomentumEq`, `colMomentumDiscretization`, `colSubDiag`, `colSuperDiag`, `colDiag`,
  `colExplicitRhs`, `colRhs`, `colTridiagMatrix`, `colMomentumDiscretization_iff_mulVec`,
  `one_le_rowDomMargin_colTridiagMatrix`, `isStrictlyRowDiagDominant_colTridiagMatrix`,
  `isUnit_colTridiagMatrix`, `det_colTridiagMatrix_ne_zero`.
- **Source-discrepancy witnesses**: `colSuperDiagPrinted`, `colExplicitRhsYBottomPrinted`,
  `colSuperDiagPrinted_disagrees_and_singular_witness`,
  `colExplicitRhsYBottomPrinted_disagrees_witness`.
- **Forward sweep & affine decomposition**: `colSweepE`, `colSweepPivot`, `colSweepF`,
  `colUpperBidiagMatrix`, `one_le_colSweepPivot`, `colSweepE_nonneg`, `colSweepE_lt_one`,
  `colTridiagMatrix_mulVec_eq_iff_colUpperBidiagMatrix`, `colPsi1`, `colPsi2`,
  `colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul`, `colPsi2_neg`.
- **Backward sweep & negative barotropic sensitivity**: `colBackSweep`, `colOmega1`, `colOmega2`,
  `colUpperBidiagMatrix_mulVec_eq_iff_omega`, `colUpperBidiagMatrix_mulVec_eq_iff_omega_vec`,
  `colTridiagMatrix_mulVec_colRhs_iff_omega`, `colMomentumDiscretization_iff_omega`,
  `colOmega2_neg`, `dotProduct_dz_colOmega2_neg`, `neg_div_mul_dotProduct_dz_colOmega2_pos`,
  `colOmega2_zero_nuFace`, `threeLayer_viscous_column_witness`.
- **Per-column $O(n_k)$ complexity**: `colCouplingOpCount`, `colCouplingOpCount_eq`,
  `colCouplingOpCount_isBigO`, `colCouplingOpCount_isTheta`, `colCouplingOpCount_isLittleO_sq`.

## Source correspondence

- `source.tex` (`arXiv:2408.00990v1`):
  - Section 3, Eqs. (10)–(15) (lines 138–177): `colUpperShearFlux`, `colLowerShearFlux`,
    `colLayerMomentumEq`, `colLayerMomentumEq_interior_iff`, `colLayerMomentumEq_top_iff`,
    `colLayerMomentumEq_bottom_iff`, `colLayerMomentumEq_single_iff`, `colMomentumDiscretization`.
  - Section 3, Eqs. (16)–(19) (lines 181–257): `colSubDiag`, `colSuperDiag`, `colDiag`,
    `colExplicitRhs`, `colRhs`, `colTridiagMatrix`, `colMomentumDiscretization_iff_mulVec`,
    `isStrictlyRowDiagDominant_colTridiagMatrix`, `isUnit_colTridiagMatrix`.
  - Section 3.1, Step 1, Eqs. (20)–(23) (lines 261–309): `colSweepE`, `colSweepPivot`, `colSweepF`,
    `colUpperBidiagMatrix`, `one_le_colSweepPivot`, `colSweepE_nonneg`, `colSweepE_lt_one`,
    `colTridiagMatrix_mulVec_eq_iff_colUpperBidiagMatrix`.
  - Section 3.2, Step 2, Lemma 1, Eqs. (24)–(26c) (lines 311–376): `colPsi1`, `colPsi2`,
    `colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul`, `colSweepF_colRhs_x_eq`,
    `colSweepF_colRhs_y_eq`, `colPsi2_neg`.
  - Section 3.3, Step 3, Lemma 2, Eqs. (27)–(31) (lines 378–454): `colOmega1`, `colOmega2`,
    `colUpperBidiagMatrix_mulVec_eq_iff_omega`, `colUpperBidiagMatrix_mulVec_eq_iff_omega_vec`,
    `colTridiagMatrix_mulVec_colRhs_iff_omega`, `colTridiagMatrix_mulVec_colRhs_x_iff_omega`,
    `colTridiagMatrix_mulVec_colRhs_y_iff_omega`, `colMomentumDiscretization_iff_omega`,
    `colOmega2_neg`, `dotProduct_dz_colOmega2_neg`, `neg_div_mul_dotProduct_dz_colOmega2_pos`,
    `colOmega2_zero_nuFace`.
  - Section 4.3, Efficiency of the Method (lines 478–485, 552–564): `colCouplingOpCount`,
    `colCouplingOpCount_eq`, `colCouplingOpCount_isBigO`, `colCouplingOpCount_isTheta`,
    `colCouplingOpCount_isLittleO_sq`.

## Formalization Notes

In `arXiv:2408.00990v1`, two sign discrepancies appear when assembling Eqs. (18)–(19) from the
discretized momentum equations in Eqs. (10)–(15):

1. **Superdiagonal sign in Eq. (18) (line 238)**: Eq. (18) prints
   $c_k = +\frac{v_{z_{k+1/2}} \Delta t}{\Delta z_{k+1/2} \Delta z_k}$, whereas rearranging the
   implicit vertical diffusion terms in Eqs. (10)–(13) onto the left-hand side yields
   $c_k = -\frac{v_{z_{k+1/2}} \Delta t}{\Delta z_{k+1/2} \Delta z_k}$ (matching $a_k \le 0$ and
   $b_k = 1 - (a_k + c_k) \ge 1$). Under strictly positive physical parameters on two-layer
   columns, `colSuperDiagPrinted_disagrees_and_singular_witness` shows that the printed positive
   sign disagrees with Eq. (12), yields a vanishing initial pivot $b_1 = 0$ at unit parameters, and
   yields a singular matrix ($\det = 0$) at $\Delta t = 1$, $\Delta z = (1, 2)$, $\Delta z_f = 1$,
   $\nu = 2$.
2. **Bottom bed-stress sign in Eq. (19) (line 255)**: Eq. (19) prints
   $+\frac{\Delta t\,\tau_{by}}{\Delta z_{i,j-1/2,n_k}}$ in $d'_{i,j-1/2,n_k}$, whereas the
   bottom-layer $v$-momentum discretization Eq. (15) (line 173, matching the $x$-component in
   Eq. (19) line 253) carries $-\frac{\Delta t\,\tau_{by}}{\Delta z_{i,j-1/2,n_k}}$
   (`colExplicitRhsYBottomPrinted_disagrees_witness`).
3. **Minor notation slips quietly normalized**: Eq. (12) (line 155) writes subscript $j + 1/2$ for
   vertical face $1 + 1/2$; Eq. (14) (line 168) writes $k$ for $n_k$; and line 422 writes
   $u_k^{n+1} - e_k u_k^{n+1} = f_k^{n+1}$ before substituting $u_{k+1}^{n+1}$ on lines 428–436.
-/

public section

namespace Papers.arxiv_2408_00990

open scoped Matrix

/-! ### 1. Vertical Water-Column Momentum Discretization and Tridiagonal Matrix -/

section ColumnDiscretization

variable {nk : ℕ}

/-- Vertical diffusive or wind shear stress across the upper horizontal face `k.castSucc` of layer
`k : Fin nk`: equals surface wind stress `tauW` at `k.1 = 0` and centered vertical diffusive flux
`nuFace k.castSucc * (uNext (k - 1) - uNext k) / dzFace k.castSucc` for `0 < k.1`. -/
noncomputable def colUpperShearFlux (dzFace nuFace : Fin (nk + 1) → ℝ) (tauW : ℝ)
    (uNext : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  if hk : k.1 = 0 then tauW
  else nuFace k.castSucc *
    (uNext ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩ - uNext k) /
    dzFace k.castSucc
theorem colUpperShearFlux_def (dzFace nuFace : Fin (nk + 1) → ℝ) (tauW : ℝ)
    (uNext : Fin nk → ℝ) (k : Fin nk) : colUpperShearFlux dzFace nuFace tauW uNext k =
      if hk : k.1 = 0 then tauW
      else nuFace k.castSucc *
        (uNext ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩ - uNext k) /
        dzFace k.castSucc := by rfl
theorem colUpperShearFlux_of_val_eq_zero (dzFace nuFace : Fin (nk + 1) → ℝ) (tauW : ℝ)
    (uNext : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colUpperShearFlux dzFace nuFace tauW uNext k = tauW := by simp [colUpperShearFlux_def, hk]
@[simp, grind =] theorem colUpperShearFlux_zero (dzFace nuFace : Fin (nk + 2) → ℝ) (tauW : ℝ)
    (uNext : Fin (nk + 1) → ℝ) : colUpperShearFlux dzFace nuFace tauW uNext 0 = tauW := by
  simp [colUpperShearFlux_def]
theorem colUpperShearFlux_of_pos (dzFace nuFace : Fin (nk + 1) → ℝ) (tauW : ℝ)
    (uNext : Fin nk → ℝ) {k : Fin nk} (hk : 0 < k.1) :
    colUpperShearFlux dzFace nuFace tauW uNext k = nuFace k.castSucc *
      (uNext ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩ - uNext k) / dzFace k.castSucc := by
  rw [colUpperShearFlux_def]
  split_ifs with h0
  · exact absurd h0 hk.ne'
  · rfl
@[simp, grind =] theorem colUpperShearFlux_succ (dzFace nuFace : Fin (nk + 2) → ℝ) (tauW : ℝ)
    (uNext : Fin (nk + 1) → ℝ) (k : Fin nk) : colUpperShearFlux dzFace nuFace tauW uNext k.succ =
      nuFace k.succ.castSucc * (uNext k.castSucc - uNext k.succ) / dzFace k.succ.castSucc := by
  rw [colUpperShearFlux_of_pos dzFace nuFace tauW uNext (Nat.succ_pos k.1)]; rfl

/-- Vertical diffusive or bed shear stress across the lower horizontal face `k.succ` of layer
`k : Fin nk`: equals centered diffusive flux above the bed (`k.1 + 1 < nk`) and prescribed bed
stress `tauB` at the bottom layer (`k.1 + 1 = nk`). -/
noncomputable def colLowerShearFlux (dzFace nuFace : Fin (nk + 1) → ℝ) (tauB : ℝ)
    (uNext : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  if hk : k.1 + 1 < nk then nuFace k.succ * (uNext k - uNext ⟨k.1 + 1, hk⟩) / dzFace k.succ
  else tauB
theorem colLowerShearFlux_def (dzFace nuFace : Fin (nk + 1) → ℝ) (tauB : ℝ)
    (uNext : Fin nk → ℝ) (k : Fin nk) : colLowerShearFlux dzFace nuFace tauB uNext k =
      if hk : k.1 + 1 < nk then nuFace k.succ * (uNext k - uNext ⟨k.1 + 1, hk⟩) / dzFace k.succ
      else tauB := by rfl
theorem colLowerShearFlux_of_lt (dzFace nuFace : Fin (nk + 1) → ℝ) (tauB : ℝ)
    (uNext : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 < nk) :
    colLowerShearFlux dzFace nuFace tauB uNext k =
      nuFace k.succ * (uNext k - uNext ⟨k.1 + 1, hk⟩) / dzFace k.succ := by
  rw [colLowerShearFlux_def]; split_ifs; rfl
@[simp, grind =] theorem colLowerShearFlux_castSucc (dzFace nuFace : Fin (nk + 2) → ℝ) (tauB : ℝ)
    (uNext : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colLowerShearFlux dzFace nuFace tauB uNext k.castSucc =
      nuFace k.castSucc.succ * (uNext k.castSucc - uNext k.succ) / dzFace k.castSucc.succ := by
  have hk : k.castSucc.1 + 1 < nk + 1 := by simp [Fin.val_castSucc]
  rw [colLowerShearFlux_of_lt dzFace nuFace tauB uNext hk]; rfl
theorem colLowerShearFlux_of_last (dzFace nuFace : Fin (nk + 1) → ℝ) (tauB : ℝ)
    (uNext : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colLowerShearFlux dzFace nuFace tauB uNext k = tauB := by
  rw [colLowerShearFlux_def]; split_ifs
  · omega
  · rfl
@[simp, grind =] theorem colLowerShearFlux_last (dzFace nuFace : Fin (nk + 2) → ℝ) (tauB : ℝ)
    (uNext : Fin (nk + 1) → ℝ) :
    colLowerShearFlux dzFace nuFace tauB uNext (Fin.last nk) = tauB :=
  colLowerShearFlux_of_last dzFace nuFace tauB uNext (by simp)

/-- Semi-implicit finite-difference horizontal momentum balance at vertical layer `k : Fin nk`. -/
def colLayerMomentumEq (g dt dh : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ) (uNext : Fin nk → ℝ)
    (k : Fin nk) : Prop :=
  (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
    (colUpperShearFlux dzFace nuFace tauW uNext k -
      colLowerShearFlux dzFace nuFace tauB uNext k) / dz k
theorem colLayerMomentumEq_def (g dt dh : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ) (uNext : Fin nk → ℝ) (k : Fin nk) :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
        (colUpperShearFlux dzFace nuFace tauW uNext k -
          colLowerShearFlux dzFace nuFace tauB uNext k) / dz k := Iff.rfl
@[simp, grind =] theorem colLayerMomentumEq_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} {k : Fin nk} :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
        (colUpperShearFlux dzFace nuFace tauW uNext k -
          colLowerShearFlux dzFace nuFace tauB uNext k) / dz k := Iff.rfl

/-- Interior-layer characterization (`0 < k.1` and `k.1 + 1 < nk`) of `colLayerMomentumEq`. -/
theorem colLayerMomentumEq_interior_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} {k : Fin nk}
    (hk0 : 0 < k.1) (hkn : k.1 + 1 < nk) :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
        (nuFace k.castSucc *
          (uNext ⟨k.1 - 1, (Nat.sub_lt hk0 zero_lt_one).trans k.2⟩ - uNext k) / dzFace k.castSucc -
          nuFace k.succ * (uNext k - uNext ⟨k.1 + 1, hkn⟩) / dzFace k.succ) / dz k := by
  rw [colLayerMomentumEq_def, colUpperShearFlux_of_pos _ _ _ _ hk0,
    colLowerShearFlux_of_lt _ _ _ _ hkn]

/-- Top-layer characterization (`k.1 = 0`, `1 < nk`) of `colLayerMomentumEq`. -/
theorem colLayerMomentumEq_top_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} {k : Fin nk} (hk0 : k.1 = 0) (hkn : 1 < nk) :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
        (tauW - nuFace k.succ * (uNext k - uNext ⟨1, hkn⟩) / dzFace k.succ) / dz k := by
  have hklt : k.1 + 1 < nk := by omega
  have h1 : (⟨k.1 + 1, hklt⟩ : Fin nk) = ⟨1, hkn⟩ := Fin.ext (by simp [hk0])
  rw [colLayerMomentumEq_def, colUpperShearFlux_of_val_eq_zero _ _ _ _ hk0,
    colLowerShearFlux_of_lt _ _ _ _ hklt, h1]

/-- Bottom-layer characterization (`0 < k.1`, `k.1 + 1 = nk`) of `colLayerMomentumEq`. -/
theorem colLayerMomentumEq_bottom_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} {k : Fin nk}
    (hk0 : 0 < k.1) (hkn : k.1 + 1 = nk) :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh +
        (nuFace k.castSucc *
          (uNext ⟨k.1 - 1, (Nat.sub_lt hk0 zero_lt_one).trans k.2⟩ - uNext k) /
            dzFace k.castSucc - tauB) / dz k := by
  rw [colLayerMomentumEq_def, colUpperShearFlux_of_pos _ _ _ _ hk0,
    colLowerShearFlux_of_last _ _ _ _ hkn]

/-- Single-layer characterization (`k.1 = 0`, `k.1 + 1 = nk`) of `colLayerMomentumEq`. -/
theorem colLayerMomentumEq_single_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} {k : Fin nk}
    (hk0 : k.1 = 0) (hkn : k.1 + 1 = nk) :
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (uNext k - uCurr k) / dt = explicitTerm k - g * deltaEta / dh + (tauW - tauB) / dz k := by
  rw [colLayerMomentumEq_def, colUpperShearFlux_of_val_eq_zero _ _ _ _ hk0,
    colLowerShearFlux_of_last _ _ _ _ hkn]

/-- Column-wide semi-implicit horizontal momentum discretization across all layers `k : Fin nk`. -/
def colMomentumDiscretization (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ)
    (uNext : Fin nk → ℝ) : Prop :=
  ∀ k : Fin nk,
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k
theorem colMomentumDiscretization_def (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ)
    (uNext : Fin nk → ℝ) :
    colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
        uNext ↔
      ∀ k : Fin nk, colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB
        deltaEta uNext k := Iff.rfl
@[simp, grind =] theorem colMomentumDiscretization_iff {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} {uCurr explicitTerm : Fin nk → ℝ}
    {tauW tauB deltaEta : ℝ} {uNext : Fin nk → ℝ} :
    colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
        uNext ↔
      ∀ k : Fin nk, colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB
        deltaEta uNext k := Iff.rfl

/-- Lower-diagonal vertical diffusion coefficient `a_k`, vanishing at `k.1 = 0` and equal to
`-(nuFace k.castSucc * dt) / (dzFace k.castSucc * dz k)` for `0 < k.1`. -/
noncomputable def colSubDiag (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (k : Fin nk) : ℝ :=
  if k.1 = 0 then 0 else -(nuFace k.castSucc * dt) / (dzFace k.castSucc * dz k)
theorem colSubDiag_def (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colSubDiag dt dz dzFace nuFace k =
      if k.1 = 0 then 0 else -(nuFace k.castSucc * dt) / (dzFace k.castSucc * dz k) := by rfl
@[simp, grind =] theorem colSubDiag_apply (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (k : Fin nk) : colSubDiag dt dz dzFace nuFace k =
      if k.1 = 0 then 0 else -(nuFace k.castSucc * dt) / (dzFace k.castSucc * dz k) := by rfl
theorem colSubDiag_of_val_eq_zero (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colSubDiag dt dz dzFace nuFace k = 0 := by simp [hk]

/-- Upper-diagonal vertical diffusion coefficient `c_k` (with physically consistent negative sign),
vanishing at `k.1 + 1 = nk` and equal to `-(nuFace k.succ * dt) / (dzFace k.succ * dz k)` above the
bottom layer. -/
noncomputable def colSuperDiag (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (k : Fin nk) : ℝ :=
  if k.1 + 1 = nk then 0 else -(nuFace k.succ * dt) / (dzFace k.succ * dz k)
theorem colSuperDiag_def (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (k : Fin nk) : colSuperDiag dt dz dzFace nuFace k =
      if k.1 + 1 = nk then 0 else -(nuFace k.succ * dt) / (dzFace k.succ * dz k) := by rfl
@[simp, grind =] theorem colSuperDiag_apply (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (k : Fin nk) : colSuperDiag dt dz dzFace nuFace k =
      if k.1 + 1 = nk then 0 else -(nuFace k.succ * dt) / (dzFace k.succ * dz k) := by rfl
theorem colSuperDiag_of_last (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colSuperDiag dt dz dzFace nuFace k = 0 := by simp [hk]

/-- Main-diagonal coefficient `b_k = 1 - (a_k + c_k)` of the vertical column tridiagonal matrix. -/
def colDiag (a c : Fin nk → ℝ) (k : Fin nk) : ℝ := 1 - (a k + c k)
theorem colDiag_def (a c : Fin nk → ℝ) (k : Fin nk) : colDiag a c k = 1 - (a k + c k) := by rfl
@[simp, grind =] theorem colDiag_apply (a c : Fin nk → ℝ) (k : Fin nk) :
    colDiag a c k = 1 - (a k + c k) := by rfl

/-- Explicit column forcing `d'_k`, adding `+ dt * tauW / dz k` at `k.1 = 0` and
`- dt * tauB / dz k` at `k.1 + 1 = nk` (so for `nk = 1` both act on layer `0`). -/
noncomputable def colExplicitRhs (dt : ℝ) (dz uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) : ℝ :=
  uCurr k + dt * explicitTerm k + (if k.1 = 0 then dt * tauW / dz k else 0) -
    (if k.1 + 1 = nk then dt * tauB / dz k else 0)
theorem colExplicitRhs_def (dt : ℝ) (dz uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) : colExplicitRhs dt dz uCurr explicitTerm tauW tauB k =
      uCurr k + dt * explicitTerm k + (if k.1 = 0 then dt * tauW / dz k else 0) -
        (if k.1 + 1 = nk then dt * tauB / dz k else 0) := by rfl
@[simp, grind =] theorem colExplicitRhs_apply (dt : ℝ) (dz uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) : colExplicitRhs dt dz uCurr explicitTerm tauW tauB k =
      uCurr k + dt * explicitTerm k + (if k.1 = 0 then dt * tauW / dz k else 0) -
        (if k.1 + 1 = nk then dt * tauB / dz k else 0) := by rfl

/-- Total column right-hand side `d_k = d'_k - g * dt * (deltaEta / dh)`. -/
noncomputable def colRhs (g dt dh : ℝ) (dPrime : Fin nk → ℝ) (deltaEta : ℝ) (k : Fin nk) : ℝ :=
  dPrime k - g * dt * (deltaEta / dh)
theorem colRhs_def (g dt dh : ℝ) (dPrime : Fin nk → ℝ) (deltaEta : ℝ) (k : Fin nk) :
    colRhs g dt dh dPrime deltaEta k = dPrime k - g * dt * (deltaEta / dh) := by rfl
@[simp, grind =] theorem colRhs_apply (g dt dh : ℝ) (dPrime : Fin nk → ℝ) (deltaEta : ℝ)
    (k : Fin nk) : colRhs g dt dh dPrime deltaEta k = dPrime k - g * dt * (deltaEta / dh) := by rfl

/-- Nonpositivity of `colSubDiag` under physical sign hypotheses. -/
theorem colSubDiag_nonpos {dt : ℝ} {dz : Fin nk → ℝ} {dzFace nuFace : Fin (nk + 1) → ℝ}
    (hdt : 0 ≤ dt) (hdz : ∀ k, 0 < dz k) (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f)
    (k : Fin nk) : colSubDiag dt dz dzFace nuFace k ≤ 0 := by
  rw [colSubDiag_def]; split_ifs
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (hnu _) hdt))
      (mul_pos (hdzF _) (hdz k)).le

/-- Nonpositivity of `colSuperDiag` under physical sign hypotheses. -/
theorem colSuperDiag_nonpos {dt : ℝ} {dz : Fin nk → ℝ} {dzFace nuFace : Fin (nk + 1) → ℝ}
    (hdt : 0 ≤ dt) (hdz : ∀ k, 0 < dz k) (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f)
    (k : Fin nk) : colSuperDiag dt dz dzFace nuFace k ≤ 0 := by
  rw [colSuperDiag_def]; split_ifs
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (hnu _) hdt))
      (mul_pos (hdzF _) (hdz k)).le

/-- When `a k ≤ 0` and `c k ≤ 0`, the main diagonal entry `colDiag a c k` is at least `1`. -/
theorem one_le_colDiag {a c : Fin nk → ℝ} (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (k : Fin nk) :
    1 ≤ colDiag a c k := by rw [colDiag_def]; linarith [ha k, hc k]

/-- Tridiagonal matrix `colTridiagMatrix a b c : Matrix (Fin nk) (Fin nk) ℝ` with main diagonal `b`,
subdiagonal `a` (`j.1 + 1 = k.1`), and superdiagonal `c` (`k.1 + 1 = j.1`). -/
def colTridiagMatrix (a b c : Fin nk → ℝ) : Matrix (Fin nk) (Fin nk) ℝ :=
  Matrix.of fun k j ↦
    if j = k then b k else if j.1 + 1 = k.1 then a k else if k.1 + 1 = j.1 then c k else 0
theorem colTridiagMatrix_def (a b c : Fin nk → ℝ) : colTridiagMatrix a b c = Matrix.of fun k j ↦
    if j = k then b k else if j.1 + 1 = k.1 then a k else if k.1 + 1 = j.1 then c k else 0 := by
  rfl
@[simp, grind =] theorem colTridiagMatrix_apply (a b c : Fin nk → ℝ) (k j : Fin nk) :
    colTridiagMatrix a b c k j =
      if j = k then b k else if j.1 + 1 = k.1 then a k else if k.1 + 1 = j.1 then c k else 0 := by
  rfl
/-- Main-diagonal entry `(colTridiagMatrix a b c) k k = b k`. -/
@[grind =] theorem colTridiagMatrix_diag (a b c : Fin nk → ℝ) (k : Fin nk) :
    colTridiagMatrix a b c k k = b k := by simp

private lemma colTridiagMatrix_entry_decomp (a b c : Fin nk → ℝ) (k j : Fin nk) :
    colTridiagMatrix a b c k j =
      (if j.1 + 1 = k.1 then a k else 0) + (if j = k then b k else 0) +
      (if k.1 + 1 = j.1 then c k else 0) := by
  rw [colTridiagMatrix_apply]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · by_cases hsub : j.1 + 1 = k.1
    · have hsup : k.1 + 1 ≠ j.1 := by omega
      simp [hjk, hsub, hsup]
    · by_cases hsup : k.1 + 1 = j.1 <;> simp [hjk, hsub, hsup]

private lemma sum_subdiag_ite (f : Fin nk → ℝ) (k : Fin nk) :
    (∑ j : Fin nk, if j.1 + 1 = k.1 then f j else 0) =
      if hk : k.1 = 0 then 0
      else f ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩ := by
  split_ifs with hk
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [hk]
  · let kPrev : Fin nk := ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩
    have hiff : ∀ j : Fin nk, (j.1 + 1 = k.1) ↔ j = kPrev := fun j ↦
      ⟨fun hj ↦ Fin.ext (by dsimp [kPrev]; omega), fun hj ↦ by subst hj; dsimp [kPrev]; omega⟩
    simp_rw [hiff]; simp [kPrev]

private lemma sum_superdiag_ite (f : Fin nk → ℝ) (k : Fin nk) :
    (∑ j : Fin nk, if k.1 + 1 = j.1 then f j else 0) =
      if hk : k.1 + 1 = nk then 0 else f ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hk⟩ := by
  split_ifs with hk
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hj : k.1 + 1 ≠ j.1 := by have := j.2; omega
      simp [hj]
  · let kNext : Fin nk := ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hk⟩
    have hiff : ∀ j : Fin nk, (k.1 + 1 = j.1) ↔ j = kNext := fun j ↦
      ⟨fun hj ↦ Fin.ext (by dsimp [kNext]; omega), fun hj ↦ by subst hj; rfl⟩
    simp_rw [hiff]; simp [kNext]

/-- Row-wise expansion of `(colTridiagMatrix a b c *ᵥ u) k`. -/
@[simp, grind =] theorem mulVec_colTridiagMatrix_apply (a b c u : Fin nk → ℝ) (k : Fin nk) :
    (colTridiagMatrix a b c *ᵥ u) k =
      (if hk0 : k.1 = 0 then 0
        else a k * u ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one).trans k.2⟩) +
      b k * u k +
      (if hkn : k.1 + 1 = nk then 0 else c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin nk, colTridiagMatrix a b c k j * u j =
      (if j.1 + 1 = k.1 then a k * u j else 0) + (if j = k then b k * u j else 0) +
      (if k.1 + 1 = j.1 then c k * u j else 0) := fun j ↦ by
    rw [colTridiagMatrix_entry_decomp]
    by_cases h1 : j.1 + 1 = k.1 <;> by_cases h2 : j = k <;> by_cases h3 : k.1 + 1 = j.1 <;>
      simp [h1, h2, h3] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, sum_subdiag_ite, sum_superdiag_ite]; simp

/-- Layerwise equivalence between `colLayerMomentumEq` and row `k` of the column tridiagonal
system whenever `dt ≠ 0`. -/
theorem colLayerMomentumEq_iff_mulVec_apply {g dt dh : ℝ} (hdt : dt ≠ 0)
    (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB deltaEta : ℝ) (uNext : Fin nk → ℝ) (k : Fin nk) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    colLayerMomentumEq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta uNext k ↔
      (colTridiagMatrix a (colDiag a c) c *ᵥ uNext) k =
        colRhs g dt dh (colExplicitRhs dt dz uCurr explicitTerm tauW tauB) deltaEta k := by
  dsimp only
  rw [colLayerMomentumEq_def, div_eq_iff hdt, mulVec_colTridiagMatrix_apply, colUpperShearFlux_def,
    colLowerShearFlux_def, colDiag_apply, colSubDiag_apply, colSuperDiag_apply, colRhs_apply,
    colExplicitRhs_apply]
  split_ifs
  all_goals try omega
  all_goals
    rw [sub_div]
    repeat rw [div_div]
    simp only [div_eq_mul_inv]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Equivalence Theorem**: for `dt ≠ 0`, `uNext : Fin nk → ℝ` satisfies the semi-implicit
vertical layer momentum discretization across all layers if and only if
`colTridiagMatrix a (colDiag a c) c *ᵥ uNext = colRhs g dt dh dPrime deltaEta`. -/
theorem colMomentumDiscretization_iff_mulVec {g dt dh : ℝ} (hdt : dt ≠ 0)
    (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB deltaEta : ℝ) (uNext : Fin nk → ℝ) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
        uNext ↔
      colTridiagMatrix a (colDiag a c) c *ᵥ uNext =
        colRhs g dt dh (colExplicitRhs dt dz uCurr explicitTerm tauW tauB) deltaEta := by
  dsimp only; rw [colMomentumDiscretization_def, funext_iff]
  exact forall_congr' fun k ↦
    colLayerMomentumEq_iff_mulVec_apply hdt dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
      uNext k

/-- Closed-form off-diagonal `ℓ₁` row sum of `colTridiagMatrix a b c` at row `k`. -/
@[simp, grind =] theorem offDiagRowSum_colTridiagMatrix (a b c : Fin nk → ℝ) (k : Fin nk) :
    (colTridiagMatrix a b c).offDiagRowSum k =
      (if k.1 = 0 then 0 else ‖a k‖) + (if k.1 + 1 = nk then 0 else ‖c k‖) := by
  have hfull : (∑ j : Fin nk, ‖colTridiagMatrix a b c k j‖) =
      (if k.1 = 0 then 0 else ‖a k‖) + ‖b k‖ + (if k.1 + 1 = nk then 0 else ‖c k‖) := by
    have hnorm : ∀ j : Fin nk, ‖colTridiagMatrix a b c k j‖ =
        (if j.1 + 1 = k.1 then ‖a k‖ else 0) + (if j = k then ‖b k‖ else 0) +
        (if k.1 + 1 = j.1 then ‖c k‖ else 0) := fun j ↦ by
      rw [colTridiagMatrix_apply]
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · by_cases hsub : j.1 + 1 = k.1
        · have hsup : k.1 + 1 ≠ j.1 := by omega
          simp [hjk, hsub, hsup]
        · by_cases hsup : k.1 + 1 = j.1 <;> simp [hjk, hsub, hsup]
    simp_rw [hnorm, Finset.sum_add_distrib, sum_subdiag_ite, sum_superdiag_ite]; simp
  have herase := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖colTridiagMatrix a b c k j‖) (Finset.mem_univ k)
  rw [colTridiagMatrix_diag, ← Matrix.offDiagRowSum_def, hfull] at herase; linarith

/-- Whenever `a k ≤ 0`, `c k ≤ 0`, and `b k = 1 - (a k + c k)`, every row diagonal-dominance margin
of `colTridiagMatrix a b c` is at least `1`. -/
theorem one_le_rowDomMargin_colTridiagMatrix {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    1 ≤ (colTridiagMatrix a b c).rowDomMargin k := by
  have hak := ha k; have hck := hc k
  have hbpos : 0 ≤ b k := by rw [hb k]; linarith
  have hdiag : ‖colTridiagMatrix a b c k k‖ = 1 - a k - c k := by
    rw [colTridiagMatrix_diag, Real.norm_of_nonneg hbpos, hb k]; ring
  have hsub_le : (if k.1 = 0 then (0 : ℝ) else ‖a k‖) ≤ -a k := by
    split_ifs; · linarith
    · rw [Real.norm_of_nonpos hak]
  have hsup_le : (if k.1 + 1 = nk then (0 : ℝ) else ‖c k‖) ≤ -c k := by
    split_ifs; · linarith
    · rw [Real.norm_of_nonpos hck]
  rw [Matrix.rowDomMargin_def, hdiag, offDiagRowSum_colTridiagMatrix]; linarith

/-- When in addition `a_0 = 0` and `c_{nk-1} = 0`, every row diagonal-dominance margin of
`colTridiagMatrix a b c` equals `1` identically. -/
theorem rowDomMargin_colTridiagMatrix_eq_one {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k))
    (ha0 : ∀ k : Fin nk, k.1 = 0 → a k = 0) (hclast : ∀ k : Fin nk, k.1 + 1 = nk → c k = 0)
    (k : Fin nk) : (colTridiagMatrix a b c).rowDomMargin k = 1 := by
  have hak := ha k; have hck := hc k
  have hbpos : 0 ≤ b k := by rw [hb k]; linarith
  have hdiag : ‖colTridiagMatrix a b c k k‖ = 1 - a k - c k := by
    rw [colTridiagMatrix_diag, Real.norm_of_nonneg hbpos, hb k]; ring
  have hsub_eq : (if k.1 = 0 then (0 : ℝ) else ‖a k‖) = -a k := by
    split_ifs with h0; · simp [ha0 k h0]
    · exact Real.norm_of_nonpos hak
  have hsup_eq : (if k.1 + 1 = nk then (0 : ℝ) else ‖c k‖) = -c k := by
    split_ifs with hn; · simp [hclast k hn]
    · exact Real.norm_of_nonpos hck
  rw [Matrix.rowDomMargin_def, hdiag, offDiagRowSum_colTridiagMatrix, hsub_eq, hsup_eq]; ring

/-- Strict row diagonal dominance of `colTridiagMatrix a b c` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem isStrictlyRowDiagDominant_colTridiagMatrix {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) :
    (colTridiagMatrix a b c).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_one
    (one_le_rowDomMargin_colTridiagMatrix ha hc hb)

/-- Unit invertibility of `colTridiagMatrix a b c` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem isUnit_colTridiagMatrix {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) :
    IsUnit (colTridiagMatrix a b c) :=
  (isStrictlyRowDiagDominant_colTridiagMatrix ha hc hb).isUnit

/-- Determinant nonvanishing of `colTridiagMatrix a b c` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem det_colTridiagMatrix_ne_zero {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) :
    (colTridiagMatrix a b c).det ≠ 0 :=
  (isStrictlyRowDiagDominant_colTridiagMatrix ha hc hb).det_ne_zero

/-- Varah `ℓ_∞` stability bound `‖(colTridiagMatrix a b c)⁻¹ *ᵥ y‖ ≤ ‖y‖`. -/
theorem norm_inv_colTridiagMatrix_mulVec_le {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (y : Fin nk → ℝ) :
    ‖(colTridiagMatrix a b c)⁻¹ *ᵥ y‖ ≤ ‖y‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one
    (one_le_rowDomMargin_colTridiagMatrix ha hc hb) y

/-- Physical water-column strict row diagonal dominance (margin `1`), unit status, and nonzero
determinant for `colSubDiag`, `colSuperDiag`, and `colDiag`. -/
theorem isStrictlyRowDiagDominant_colSubDiag {dt : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hdt : 0 ≤ dt) (hdz : ∀ k, 0 < dz k)
    (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    let A := colTridiagMatrix a (colDiag a c) c
    (∀ k, A.rowDomMargin k = 1) ∧ A.IsStrictlyRowDiagDominant ∧ IsUnit A ∧ A.det ≠ 0 := by
  dsimp only
  set a := colSubDiag dt dz dzFace nuFace
  set c := colSuperDiag dt dz dzFace nuFace
  have ha := colSubDiag_nonpos hdt hdz hdzF hnu
  have hc := colSuperDiag_nonpos hdt hdz hdzF hnu
  have hb : ∀ k, colDiag a c k = 1 - (a k + c k) := fun _ ↦ rfl
  exact ⟨rowDomMargin_colTridiagMatrix_eq_one ha hc hb
      (fun _ hk ↦ colSubDiag_of_val_eq_zero dt dz dzFace nuFace hk)
      (fun _ hk ↦ colSuperDiag_of_last dt dz dzFace nuFace hk),
    isStrictlyRowDiagDominant_colTridiagMatrix ha hc hb,
    isUnit_colTridiagMatrix ha hc hb, det_colTridiagMatrix_ne_zero ha hc hb⟩

end ColumnDiscretization

/-! ### 2. Forward Sweep (Step 1) -/

section ForwardSweep

variable {nk : ℕ}

/-- Forward-sweep superdiagonal sequence `e_k = -c_k / (a_k e_{k-1} + b_k)` with `e_0 = 0`. -/
noncomputable def colSweepE (a b c : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  -c k / (a k *
    (if hk : k.1 = 0 then 0
      else colSweepE a b c ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩) +
    b k)
termination_by k.1

/-- Forward-sweep pivot `a_k e_{k-1} + b_k` at layer `k : Fin nk`, with `e_0 = 0`. -/
noncomputable def colSweepPivot (a b c : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  a k *
    (if hk : k.1 = 0 then 0
      else colSweepE a b c ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩) +
    b k
theorem colSweepPivot_def (a b c : Fin nk → ℝ) (k : Fin nk) : colSweepPivot a b c k =
    a k *
      (if hk : k.1 = 0 then 0
        else colSweepE a b c
          ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩) + b k := by rfl
theorem colSweepE_def (a b c : Fin nk → ℝ) (k : Fin nk) :
    colSweepE a b c k = -c k / colSweepPivot a b c k := by rw [colSweepE, colSweepPivot_def]
theorem colSweepPivot_of_val_eq_zero (a b c : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colSweepPivot a b c k = b k := by simp [colSweepPivot_def, hk]
@[simp, grind =] theorem colSweepPivot_zero (a b c : Fin (nk + 1) → ℝ) :
    colSweepPivot a b c 0 = b 0 := by simp [colSweepPivot_def]
theorem colSweepPivot_of_pos (a b c : Fin nk → ℝ) {k : Fin nk} (hk : 0 < k.1) :
    colSweepPivot a b c k =
      a k * colSweepE a b c ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩ + b k := by
  rw [colSweepPivot_def]; split_ifs with h0
  · exact absurd h0 hk.ne'
  · rfl
@[simp, grind =] theorem colSweepPivot_succ (a b c : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colSweepPivot a b c k.succ = a k.succ * colSweepE a b c k.castSucc + b k.succ := by
  rw [colSweepPivot_of_pos a b c (Nat.succ_pos k.1)]; rfl
theorem colSweepE_of_val_eq_zero (a b c : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colSweepE a b c k = -c k / b k := by rw [colSweepE_def, colSweepPivot_of_val_eq_zero a b c hk]
@[simp, grind =] theorem colSweepE_zero (a b c : Fin (nk + 1) → ℝ) :
    colSweepE a b c 0 = -c 0 / b 0 := by rw [colSweepE_def, colSweepPivot_zero]
@[simp, grind =] theorem colSweepE_succ (a b c : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colSweepE a b c k.succ = -c k.succ / (a k.succ * colSweepE a b c k.castSucc + b k.succ) := by
  rw [colSweepE_def, colSweepPivot_succ]

/-- Whenever `c k = 0` (in particular at the bottom layer for `colSuperDiag`), `colSweepE` is `0`.
-/
theorem colSweepE_eq_zero_of_c_eq_zero (a b c : Fin nk → ℝ) {k : Fin nk} (hc : c k = 0) :
    colSweepE a b c k = 0 := by rw [colSweepE_def, hc, neg_zero, zero_div]
theorem colSweepE_colSuperDiag_of_last (a b : Fin nk → ℝ) (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colSweepE a b (colSuperDiag dt dz dzFace nuFace) k = 0 :=
  colSweepE_eq_zero_of_c_eq_zero a b _ (colSuperDiag_of_last dt dz dzFace nuFace hk)
@[simp, grind =] theorem colSweepE_colSuperDiag_last (a b : Fin (nk + 1) → ℝ) (dt : ℝ)
    (dz : Fin (nk + 1) → ℝ) (dzFace nuFace : Fin (nk + 2) → ℝ) :
    colSweepE a b (colSuperDiag dt dz dzFace nuFace) (Fin.last nk) = 0 :=
  colSweepE_colSuperDiag_of_last a b dt dz dzFace nuFace (by simp)

/-- Forward-sweep right-hand side `f_k = (d_k - a_k f_{k-1}) / colSweepPivot a b c k` (`f_0 = 0`).
-/
noncomputable def colSweepF (a b c d : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  (d k - a k *
    (if hk : k.1 = 0 then 0
      else colSweepF a b c d ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩))
    / colSweepPivot a b c k
termination_by k.1
theorem colSweepF_def (a b c d : Fin nk → ℝ) (k : Fin nk) : colSweepF a b c d k =
    (d k - a k *
      (if hk : k.1 = 0 then 0
        else colSweepF a b c d
          ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩)) /
      colSweepPivot a b c k := by rw [colSweepF]
theorem colSweepF_of_val_eq_zero (a b c d : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colSweepF a b c d k = d k / b k := by
  rw [colSweepF_def, colSweepPivot_of_val_eq_zero a b c hk]; simp [hk]
@[simp, grind =] theorem colSweepF_zero (a b c d : Fin (nk + 1) → ℝ) :
    colSweepF a b c d 0 = d 0 / b 0 := colSweepF_of_val_eq_zero a b c d rfl
theorem colSweepF_of_pos (a b c d : Fin nk → ℝ) {k : Fin nk} (hk : 0 < k.1) :
    colSweepF a b c d k =
      (d k - a k * colSweepF a b c d ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩) /
        colSweepPivot a b c k := by
  rw [colSweepF_def]; split_ifs with h0
  · exact absurd h0 hk.ne'
  · rfl
@[simp, grind =] theorem colSweepF_succ (a b c d : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colSweepF a b c d k.succ =
      (d k.succ - a k.succ * colSweepF a b c d k.castSucc) / colSweepPivot a b c k.succ := by
  rw [colSweepF_of_pos a b c d (Nat.succ_pos k.1)]; rfl

/-- Upper-bidiagonal forward-sweep matrix with `1` on the main diagonal and `-e_k` on `k.1 + 1 = j`.
-/
def colUpperBidiagMatrix (e : Fin nk → ℝ) : Matrix (Fin nk) (Fin nk) ℝ :=
  Matrix.of fun k j ↦ if j = k then 1 else if k.1 + 1 = j.1 then -e k else 0
theorem colUpperBidiagMatrix_def (e : Fin nk → ℝ) : colUpperBidiagMatrix e =
    Matrix.of fun k j ↦ if j = k then 1 else if k.1 + 1 = j.1 then -e k else 0 := by rfl
@[simp, grind =] theorem colUpperBidiagMatrix_apply (e : Fin nk → ℝ) (k j : Fin nk) :
    colUpperBidiagMatrix e k j = if j = k then 1 else if k.1 + 1 = j.1 then -e k else 0 := by
  rfl
/-- Main-diagonal entry `(colUpperBidiagMatrix e) k k = 1`. -/
@[grind =] theorem colUpperBidiagMatrix_diag (e : Fin nk → ℝ) (k : Fin nk) :
    colUpperBidiagMatrix e k k = 1 := by simp

/-- Row-wise expansion of `(colUpperBidiagMatrix e *ᵥ u) k`. -/
@[simp, grind =] theorem mulVec_colUpperBidiagMatrix_apply (e u : Fin nk → ℝ) (k : Fin nk) :
    (colUpperBidiagMatrix e *ᵥ u) k =
      u k - if hkn : k.1 + 1 = nk then 0 else e k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin nk, colUpperBidiagMatrix e k j * u j =
      (if j = k then u j else 0) + (if k.1 + 1 = j.1 then -(e k * u j) else 0) := fun j ↦ by
    rw [colUpperBidiagMatrix_apply]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · by_cases hsup : k.1 + 1 = j.1 <;> simp [hjk, hsup]
  simp_rw [hterm, Finset.sum_add_distrib, sum_superdiag_ite]; simp; split_ifs <;> ring

private lemma colSweepPivot_and_colSweepE_bounds_aux {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) :
    ∀ (m : ℕ) (hm : m < nk),
      1 ≤ colSweepPivot a b c ⟨m, hm⟩ ∧ 0 ≤ colSweepE a b c ⟨m, hm⟩ ∧ colSweepE a b c ⟨m, hm⟩ < 1
  | 0, hm => by
      let k0 : Fin nk := ⟨0, hm⟩
      have hpiv : 1 ≤ colSweepPivot a b c k0 := by
        rw [colSweepPivot_of_val_eq_zero a b c (k := k0) rfl, hb k0]; linarith [ha k0, hc k0]
      have hpiv_pos : 0 < colSweepPivot a b c k0 := zero_lt_one.trans_le hpiv
      refine ⟨hpiv, ?_, ?_⟩
      · rw [colSweepE_def]; exact div_nonneg (neg_nonneg.mpr (hc k0)) hpiv_pos.le
      · rw [colSweepE_def, div_lt_one hpiv_pos, colSweepPivot_of_val_eq_zero a b c (k := k0) rfl,
          hb k0]
        linarith [ha k0]
  | m + 1, hm => by
      have hm' : m < nk := Nat.lt_of_succ_lt hm
      obtain ⟨_, _, he_lt_prev⟩ := colSweepPivot_and_colSweepE_bounds_aux ha hc hb m hm'
      let k : Fin nk := ⟨m + 1, hm⟩
      let kPrev : Fin nk := ⟨m, hm'⟩
      have hpiv_eq : colSweepPivot a b c k = 1 + (-a k) * (1 - colSweepE a b c kPrev) - c k := by
        rw [colSweepPivot_of_pos a b c (k := k) (Nat.succ_pos m), hb k]
        change a k * colSweepE a b c kPrev + (1 - (a k + c k)) =
          1 + (-a k) * (1 - colSweepE a b c kPrev) - c k
        ring
      have hterm : 0 ≤ (-a k) * (1 - colSweepE a b c kPrev) :=
        mul_nonneg (neg_nonneg.mpr (ha k)) (sub_nonneg.mpr he_lt_prev.le)
      have hpiv : 1 ≤ colSweepPivot a b c k := by rw [hpiv_eq]; linarith [hc k]
      have hpiv_pos : 0 < colSweepPivot a b c k := zero_lt_one.trans_le hpiv
      refine ⟨hpiv, ?_, ?_⟩
      · rw [colSweepE_def]; exact div_nonneg (neg_nonneg.mpr (hc k)) hpiv_pos.le
      · rw [colSweepE_def, div_lt_one hpiv_pos, hpiv_eq]; linarith

/-- Uniform lower bound `1 ≤ colSweepPivot a b c k` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem one_le_colSweepPivot {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    1 ≤ colSweepPivot a b c k := (colSweepPivot_and_colSweepE_bounds_aux ha hc hb k.1 k.2).1

/-- Strict positivity `0 < colSweepPivot a b c k` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem colSweepPivot_pos {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    0 < colSweepPivot a b c k := zero_lt_one.trans_le (one_le_colSweepPivot ha hc hb k)

/-- Nonvanishing `colSweepPivot a b c k ≠ 0` under `a k ≤ 0`, `c k ≤ 0`, `b k = 1 - (a k + c k)`. -/
theorem colSweepPivot_ne_zero {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    colSweepPivot a b c k ≠ 0 := (colSweepPivot_pos ha hc hb k).ne'

/-- Nonnegativity `0 ≤ colSweepE a b c k` under `a k ≤ 0`, `c k ≤ 0`, `b k = 1 - (a k + c k)`. -/
theorem colSweepE_nonneg {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    0 ≤ colSweepE a b c k := (colSweepPivot_and_colSweepE_bounds_aux ha hc hb k.1 k.2).2.1

/-- Strict contraction `colSweepE a b c k < 1` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem colSweepE_lt_one {a b c : Fin nk → ℝ}
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    colSweepE a b c k < 1 := (colSweepPivot_and_colSweepE_bounds_aux ha hc hb k.1 k.2).2.2

/-- Physical water-column specialization of forward-sweep pivot and `colSweepE` bounds. -/
theorem colSweepPivot_and_colSweepE_colSubDiag {dt : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hdt : 0 ≤ dt) (hdz : ∀ k, 0 < dz k)
    (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f) (k : Fin nk) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    let b := colDiag a c
    1 ≤ colSweepPivot a b c k ∧ colSweepPivot a b c k ≠ 0 ∧
      0 ≤ colSweepE a b c k ∧ colSweepE a b c k < 1 := by
  dsimp only
  have ha := colSubDiag_nonpos hdt hdz hdzF hnu
  have hc := colSuperDiag_nonpos hdt hdz hdzF hnu
  exact ⟨one_le_colSweepPivot ha hc (fun _ ↦ rfl) k, colSweepPivot_ne_zero ha hc (fun _ ↦ rfl) k,
    colSweepE_nonneg ha hc (fun _ ↦ rfl) k, colSweepE_lt_one ha hc (fun _ ↦ rfl) k⟩

private lemma forward_sweep_imp_aux {a b c u d : Fin nk → ℝ}
    (hpiv : ∀ k : Fin nk, colSweepPivot a b c k ≠ 0)
    (hTri : ∀ k : Fin nk, (colTridiagMatrix a b c *ᵥ u) k = d k) :
    ∀ (m : ℕ) (hm : m < nk),
      (colUpperBidiagMatrix (colSweepE a b c) *ᵥ u) ⟨m, hm⟩ = colSweepF a b c d ⟨m, hm⟩
  | 0, hm => by
      let k0 : Fin nk := ⟨0, hm⟩
      have hrow := hTri k0
      have hp0 : b k0 ≠ 0 := by
        simpa [colSweepPivot_of_val_eq_zero a b c (k := k0) rfl] using hpiv k0
      rw [mulVec_colTridiagMatrix_apply] at hrow
      rw [mulVec_colUpperBidiagMatrix_apply, colSweepF_of_val_eq_zero a b c d (k := k0) rfl]
      by_cases hkn : k0.1 + 1 = nk
      · simp only [k0, ↓reduceDIte, zero_add, hkn, add_zero, sub_zero] at hrow ⊢
        exact (eq_div_iff hp0).mpr (by linear_combination hrow)
      · simp only [k0, ↓reduceDIte, zero_add, hkn] at hrow ⊢
        rw [colSweepE_of_val_eq_zero a b c (k := k0) rfl]
        apply (mul_right_inj' hp0).mp
        calc
          b k0 * (u k0 - -c k0 / b k0 * u ⟨1, Nat.lt_of_le_of_ne hm hkn⟩)
              = b k0 * u k0 + (b k0 * (c k0 / b k0)) * u ⟨1, Nat.lt_of_le_of_ne hm hkn⟩ := by ring
          _ = b k0 * u k0 + c k0 * u ⟨1, Nat.lt_of_le_of_ne hm hkn⟩ := by
                rw [mul_div_cancel₀ _ hp0]
          _ = d k0 := hrow
          _ = b k0 * (d k0 / b k0) := (mul_div_cancel₀ _ hp0).symm
  | m + 1, hm => by
      have hm' : m < nk := Nat.lt_of_succ_lt hm
      let k : Fin nk := ⟨m + 1, hm⟩
      let kPrev : Fin nk := ⟨m, hm'⟩
      have ih := forward_sweep_imp_aux hpiv hTri m hm'
      rw [mulVec_colUpperBidiagMatrix_apply] at ih
      split_ifs at ih with hlast
      · dsimp only at hlast; omega
      · have huPrev : u kPrev = colSweepF a b c d kPrev + colSweepE a b c kPrev * u k := by
          change u kPrev - colSweepE a b c kPrev * u k = colSweepF a b c d kPrev at ih
          linarith
        have hrow := hTri k
        have hk0 : k.1 ≠ 0 := Nat.succ_ne_zero m
        rw [mulVec_colTridiagMatrix_apply] at hrow; simp only [hk0, ↓reduceDIte] at hrow
        change a k * u kPrev + b k * u k +
          (if hkn : k.1 + 1 = nk then 0 else c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩) = d k
          at hrow
        rw [huPrev] at hrow
        have hpiv_eq : colSweepPivot a b c k = a k * colSweepE a b c kPrev + b k :=
          colSweepPivot_of_pos a b c (k := k) (Nat.succ_pos m)
        have hpk : colSweepPivot a b c k ≠ 0 := hpiv k
        rw [mulVec_colUpperBidiagMatrix_apply, colSweepF_of_pos a b c d (k := k) (Nat.succ_pos m)]
        change u k -
          (if hkn : k.1 + 1 = nk then 0
            else colSweepE a b c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩) =
          (d k - a k * colSweepF a b c d kPrev) / colSweepPivot a b c k
        by_cases hkn : k.1 + 1 = nk
        · simp only [hkn, ↓reduceDIte, add_zero, sub_zero] at hrow ⊢
          exact (eq_div_iff hpk).mpr (by rw [hpiv_eq]; linear_combination hrow)
        · simp only [hkn, ↓reduceDIte] at hrow ⊢
          rw [colSweepE_def]
          apply (mul_right_inj' hpk).mp
          calc
            colSweepPivot a b c k *
                (u k - -c k / colSweepPivot a b c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩)
                = colSweepPivot a b c k * u k +
                    (colSweepPivot a b c k * (c k / colSweepPivot a b c k)) *
                      u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by ring
            _ = (a k * colSweepE a b c kPrev + b k) * u k +
                  c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by
                  rw [mul_div_cancel₀ _ hpk, hpiv_eq]
            _ = d k - a k * colSweepF a b c d kPrev := by linear_combination hrow
            _ = colSweepPivot a b c k *
                  ((d k - a k * colSweepF a b c d kPrev) / colSweepPivot a b c k) :=
                  (mul_div_cancel₀ _ hpk).symm

/-- **Forward Sweep Equivalence Theorem**: when every forward-sweep pivot `colSweepPivot a b c k` is
nonzero, `colTridiagMatrix a b c *ᵥ u = d` is equivalent to
`colUpperBidiagMatrix (colSweepE a b c) *ᵥ u = colSweepF a b c d`. -/
theorem colTridiagMatrix_mulVec_eq_iff_colUpperBidiagMatrix {a b c : Fin nk → ℝ}
    (hpiv : ∀ k : Fin nk, colSweepPivot a b c k ≠ 0) (u d : Fin nk → ℝ) :
    colTridiagMatrix a b c *ᵥ u = d ↔
      colUpperBidiagMatrix (colSweepE a b c) *ᵥ u = colSweepF a b c d := by
  simp only [funext_iff]
  refine ⟨fun hTri k ↦ forward_sweep_imp_aux hpiv hTri k.1 k.2, fun hBi k ↦ ?_⟩
  have hrow := congrArg (colSweepPivot a b c k * ·) (hBi k)
  have hpk : colSweepPivot a b c k ≠ 0 := hpiv k
  rw [mulVec_colUpperBidiagMatrix_apply, colSweepF_def, mul_div_cancel₀ _ hpk] at hrow
  have hsup : colSweepPivot a b c k *
      (if hkn : k.1 + 1 = nk then 0
        else colSweepE a b c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩) =
      if hkn : k.1 + 1 = nk then 0 else -c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by
    split_ifs with hkn
    · ring
    · rw [colSweepE_def]
      calc
        colSweepPivot a b c k *
            (-c k / colSweepPivot a b c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩)
            = (colSweepPivot a b c k * (-c k / colSweepPivot a b c k)) *
                u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by ring
        _ = -c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩ := by rw [mul_div_cancel₀ _ hpk]
  rw [mul_sub, hsup] at hrow
  rw [mulVec_colTridiagMatrix_apply]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte, mul_zero, sub_zero, zero_add,
      colSweepPivot_of_val_eq_zero a b c hk0] at hrow ⊢
    by_cases h1 : 1 = nk <;> simp only [h1, ↓reduceDIte] at hrow ⊢ <;> linarith
  · let kPrev : Fin nk := ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one).trans k.2⟩
    have hPrev := hBi kPrev
    have hPrevNotLast : kPrev.1 + 1 ≠ nk := by dsimp [kPrev]; omega
    have hkEq : (⟨kPrev.1 + 1, Nat.lt_of_le_of_ne kPrev.2 hPrevNotLast⟩ : Fin nk) = k :=
      Fin.ext (by dsimp [kPrev]; omega)
    rw [mulVec_colUpperBidiagMatrix_apply] at hPrev
    simp only [hPrevNotLast, ↓reduceDIte, hkEq] at hPrev
    simp only [hk0, ↓reduceDIte, colSweepPivot_of_pos a b c (Nat.pos_of_ne_zero hk0)] at hrow ⊢
    change (a k * colSweepE a b c kPrev + b k) * u k -
      (if hkn : k.1 + 1 = nk then 0 else -c k * u ⟨k.1 + 1, Nat.lt_of_le_of_ne k.2 hkn⟩) =
      d k - a k * colSweepF a b c d kPrev at hrow
    by_cases hkn : k.1 + 1 = nk <;> simp only [hkn, ↓reduceDIte] at hrow ⊢ <;>
      linear_combination hrow + a k * hPrev

end ForwardSweep

/-! ### 3. Source Discrepancy Counterexamples for Printed Superdiagonal and Bed-Stress Signs -/

section ErrataCounterexamples

/-- Printed positive-sign superdiagonal formula `+(nuFace k.succ * dt) / (dzFace k.succ * dz k)` for
`k.1 + 1 < nk` (with `0` at `k.1 + 1 = nk`), formalized to witness the sign discrepancy. -/
noncomputable def colSuperDiagPrinted {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (k : Fin nk) : ℝ :=
  if k.1 + 1 = nk then 0 else (nuFace k.succ * dt) / (dzFace k.succ * dz k)
theorem colSuperDiagPrinted_def {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (k : Fin nk) : colSuperDiagPrinted dt dz dzFace nuFace k =
      if k.1 + 1 = nk then 0 else (nuFace k.succ * dt) / (dzFace k.succ * dz k) := by rfl

/-- Printed bottom-layer `y`-forcing formula with `+ dt * tauBy / dzBottom` in place of
`- dt * tauBy / dzBottom`. -/
noncomputable def colExplicitRhsYBottomPrinted
    (dt dzBottom vCurrBottom explicitBottom tauBy : ℝ) : ℝ :=
  vCurrBottom + dt * explicitBottom + dt * tauBy / dzBottom
theorem colExplicitRhsYBottomPrinted_def (dt dzBottom vCurrBottom explicitBottom tauBy : ℝ) :
    colExplicitRhsYBottomPrinted dt dzBottom vCurrBottom explicitBottom tauBy =
      vCurrBottom + dt * explicitBottom + dt * tauBy / dzBottom := by rfl

/-- **Counterexample for the printed positive sign on `c_k`**: on two-layer water columns (`nk = 2`)
with strictly positive physical parameters (`0 < dt`, `0 < dz k`, `0 < dzFace f`, `0 < nuFace f`),
`colSuperDiagPrinted` disagrees with the top-layer momentum discretization, can produce a vanishing
first forward-sweep pivot `b 0 = colSweepPivot 0 = 0`, and can yield a singular matrix `det = 0`. -/
theorem colSuperDiagPrinted_disagrees_and_singular_witness :
    (let dt : ℝ := 1; let dz : Fin 2 → ℝ := ![1, 1]
     let dzFace : Fin 3 → ℝ := ![1, 1, 1]; let nuFace : Fin 3 → ℝ := ![1, 1, 1]
     let uCurr : Fin 2 → ℝ := ![-1, 2]; let uNext : Fin 2 → ℝ := ![0, 1]
     let a := colSubDiag dt dz dzFace nuFace
     let cP := colSuperDiagPrinted dt dz dzFace nuFace
     let bP := colDiag a cP
     0 < dt ∧ (∀ k, 0 < dz k) ∧ (∀ f, 0 < dzFace f) ∧ (∀ f, 0 < nuFace f) ∧
       colMomentumDiscretization (981 / 100) dt 1 dz dzFace nuFace uCurr 0 0 0 0 uNext ∧
       colTridiagMatrix a bP cP *ᵥ uNext ≠
         colRhs (981 / 100) dt 1 (colExplicitRhs dt dz uCurr 0 0 0) 0 ∧
       bP 0 = 0 ∧ colSweepPivot a bP cP 0 = 0) ∧
    (let dt : ℝ := 1; let dz : Fin 2 → ℝ := ![1, 2]
     let dzFace : Fin 3 → ℝ := ![1, 1, 1]; let nuFace : Fin 3 → ℝ := ![2, 2, 2]
     let a := colSubDiag dt dz dzFace nuFace
     let cP := colSuperDiagPrinted dt dz dzFace nuFace
     let cR := colSuperDiag dt dz dzFace nuFace
     0 < dt ∧ (∀ k, 0 < dz k) ∧ (∀ f, 0 < dzFace f) ∧ (∀ f, 0 < nuFace f) ∧
       (colTridiagMatrix a (colDiag a cP) cP).det = 0 ∧
       (colTridiagMatrix a (colDiag a cR) cR).det = 4) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨by norm_num, fun k ↦ by fin_cases k <;> norm_num,
      fun f ↦ by fin_cases f <;> norm_num, fun f ↦ by fin_cases f <;> norm_num, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;>
        simp [colLayerMomentumEq_def, colUpperShearFlux_def, colLowerShearFlux_def]; norm_num
    · intro hEq
      have h0 := congr_fun hEq 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, colSuperDiagPrinted_def] at h0
      norm_num at h0
    · simp [colSuperDiagPrinted_def]
    · simp [colSuperDiagPrinted_def]
  · dsimp only
    refine ⟨by norm_num, fun k ↦ by fin_cases k <;> norm_num,
      fun f ↦ by fin_cases f <;> norm_num, fun f ↦ by fin_cases f <;> norm_num, ?_, ?_⟩
    · rw [Matrix.det_fin_two]; simp [colSuperDiagPrinted_def]; norm_num
    · rw [Matrix.det_fin_two]; simp; norm_num

/-- **Counterexample for the printed positive sign on `tauBy` in bottom-layer `y`-forcing**:
disagrees whenever `dt ≠ 0`, `dzBottom ≠ 0`, `tauBy ≠ 0`, and violates the bottom-layer `v`-momentum
balance on a concrete two-layer column (`dt = 1`, `dz = ![1, 1]`, `tauBy = 1`). -/
theorem colExplicitRhsYBottomPrinted_disagrees_witness :
    (∀ {dt dzBottom vCurrBottom explicitBottom tauBy : ℝ},
      dt ≠ 0 → dzBottom ≠ 0 → tauBy ≠ 0 →
        colExplicitRhsYBottomPrinted dt dzBottom vCurrBottom explicitBottom tauBy ≠
          vCurrBottom + dt * explicitBottom - dt * tauBy / dzBottom) ∧
    (let dt : ℝ := 1; let dz : Fin 2 → ℝ := ![1, 1]
     let dzFace : Fin 3 → ℝ := ![1, 1, 1]; let nuFace : Fin 3 → ℝ := ![1, 1, 1]
     let vCurr : Fin 2 → ℝ := ![0, 1]; let vNext : Fin 2 → ℝ := ![0, 0]
     let a := colSubDiag dt dz dzFace nuFace
     let c := colSuperDiag dt dz dzFace nuFace
     colMomentumDiscretization (981 / 100) dt 1 dz dzFace nuFace vCurr 0 0 1 0 vNext ∧
       (colTridiagMatrix a (colDiag a c) c *ᵥ vNext) 1 ≠
         colExplicitRhsYBottomPrinted dt (dz 1) (vCurr 1) 0 1 - (981 / 100) * dt * (0 / 1)) := by
  refine ⟨fun {dt dzB vC expB tauBy} hdt hdz htau hEq ↦ ?_, ?_⟩
  · rw [colExplicitRhsYBottomPrinted_def] at hEq
    have hzero : dt * tauBy / dzB = 0 := by linarith
    rcases div_eq_zero_iff.mp hzero with hmul | hdz0
    · exact (mul_ne_zero hdt htau) hmul
    · exact hdz hdz0
  · dsimp only
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [colLayerMomentumEq_def, colUpperShearFlux_def, colLowerShearFlux_def]
    · simp [Matrix.mulVec, colExplicitRhsYBottomPrinted_def]; norm_num

end ErrataCounterexamples

/-! ### 4. Decomposing the Forward-Sweep Right-Hand Side (Step 2 / Lemma 1) -/

section DecomposeRhs

variable {nk : ℕ}

/-- Explicit-part forward-sweep sequence `ψ_k^{(1)} = (d'_k - a_k ψ_{k-1}^{(1)}) / pivot_k`
(`ψ_0^{(1)} = 0`). -/
noncomputable def colPsi1 (a b c dPrime : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  colSweepF a b c dPrime k
theorem colPsi1_def (a b c dPrime : Fin nk → ℝ) (k : Fin nk) : colPsi1 a b c dPrime k =
    (dPrime k - a k *
      (if hk : k.1 = 0 then 0
        else colPsi1 a b c dPrime
          ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩)) /
      colSweepPivot a b c k := colSweepF_def a b c dPrime k
theorem colPsi1_of_val_eq_zero (a b c dPrime : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colPsi1 a b c dPrime k = dPrime k / b k := colSweepF_of_val_eq_zero a b c dPrime hk
@[simp, grind =] theorem colPsi1_zero (a b c dPrime : Fin (nk + 1) → ℝ) :
    colPsi1 a b c dPrime 0 = dPrime 0 / b 0 := colSweepF_zero a b c dPrime
theorem colPsi1_of_pos (a b c dPrime : Fin nk → ℝ) {k : Fin nk} (hk : 0 < k.1) :
    colPsi1 a b c dPrime k =
      (dPrime k - a k * colPsi1 a b c dPrime ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩) /
        colSweepPivot a b c k := colSweepF_of_pos a b c dPrime hk
@[simp, grind =] theorem colPsi1_succ (a b c dPrime : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colPsi1 a b c dPrime k.succ =
      (dPrime k.succ - a k.succ * colPsi1 a b c dPrime k.castSucc) /
        colSweepPivot a b c k.succ := colSweepF_succ a b c dPrime k

/-- Elevation-gradient forward-sweep sequence
`ψ_k^{(2)} = (-g * (dt / dh) - a_k ψ_{k-1}^{(2)}) / pivot_k` (`ψ_0^{(2)} = 0`). -/
noncomputable def colPsi2 (g dt dh : ℝ) (a b c : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  colSweepF a b c (fun _ ↦ -g * (dt / dh)) k
theorem colPsi2_def (g dt dh : ℝ) (a b c : Fin nk → ℝ) (k : Fin nk) : colPsi2 g dt dh a b c k =
    (-g * (dt / dh) - a k *
      (if hk : k.1 = 0 then 0
        else colPsi2 g dt dh a b c
          ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one).trans k.2⟩)) /
      colSweepPivot a b c k := colSweepF_def a b c _ k
theorem colPsi2_of_val_eq_zero (g dt dh : ℝ) (a b c : Fin nk → ℝ) {k : Fin nk} (hk : k.1 = 0) :
    colPsi2 g dt dh a b c k = (-g * (dt / dh)) / b k := colSweepF_of_val_eq_zero a b c _ hk
@[simp, grind =] theorem colPsi2_zero (g dt dh : ℝ) (a b c : Fin (nk + 1) → ℝ) :
    colPsi2 g dt dh a b c 0 = (-g * (dt / dh)) / b 0 := colSweepF_zero a b c _
theorem colPsi2_of_pos (g dt dh : ℝ) (a b c : Fin nk → ℝ) {k : Fin nk} (hk : 0 < k.1) :
    colPsi2 g dt dh a b c k =
      (-g * (dt / dh) -
        a k * colPsi2 g dt dh a b c ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩) /
        colSweepPivot a b c k := colSweepF_of_pos a b c _ hk
@[simp, grind =] theorem colPsi2_succ (g dt dh : ℝ) (a b c : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colPsi2 g dt dh a b c k.succ =
      (-g * (dt / dh) - a k.succ * colPsi2 g dt dh a b c k.castSucc) /
        colSweepPivot a b c k.succ := colSweepF_succ a b c _ k

/-- **Affine decomposition of the forward-sweep right-hand side**: for every layer `k : Fin nk` and
free-surface difference `deltaEta`, `colSweepF a b c (colRhs g dt dh dPrime deltaEta) k` equals
`colPsi1 a b c dPrime k + colPsi2 g dt dh a b c k * deltaEta`. -/
theorem colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul (g dt dh : ℝ)
    (a b c dPrime : Fin nk → ℝ) (deltaEta : ℝ) (k : Fin nk) :
    colSweepF a b c (colRhs g dt dh dPrime deltaEta) k =
      colPsi1 a b c dPrime k + colPsi2 g dt dh a b c k * deltaEta := by
  rcases k with ⟨m, hm⟩; induction m with
  | zero =>
      rw [colSweepF_of_val_eq_zero _ _ _ _ (k := ⟨0, hm⟩) rfl,
        colPsi1_of_val_eq_zero _ _ _ _ (k := ⟨0, hm⟩) rfl,
        colPsi2_of_val_eq_zero _ _ _ _ _ _ (k := ⟨0, hm⟩) rfl, colRhs_def]
      ring
  | succ m ih =>
      have hm' : m < nk := Nat.lt_of_succ_lt hm
      have hprev : (⟨(⟨m + 1, hm⟩ : Fin nk).1 - 1,
        (Nat.sub_lt (Nat.succ_pos m) zero_lt_one).trans hm⟩ : Fin nk) = ⟨m, hm'⟩ := rfl
      rw [colSweepF_of_pos _ _ _ _ (k := ⟨m + 1, hm⟩) (Nat.succ_pos m),
        colPsi1_of_pos _ _ _ _ (k := ⟨m + 1, hm⟩) (Nat.succ_pos m),
        colPsi2_of_pos _ _ _ _ _ _ (k := ⟨m + 1, hm⟩) (Nat.succ_pos m), hprev, ih hm', colRhs_def]
      ring

/-- `x`-direction specialization of `colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul`. -/
theorem colSweepF_colRhs_x_eq (g dt dx : ℝ) (a b c dPrime : Fin nk → ℝ)
    (zetaCurr zetaPrevX : ℝ) (k : Fin nk) :
    colSweepF a b c (colRhs g dt dx dPrime (zetaCurr - zetaPrevX)) k =
      colPsi1 a b c dPrime k + colPsi2 g dt dx a b c k * (zetaCurr - zetaPrevX) :=
  colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul g dt dx a b c dPrime (zetaCurr - zetaPrevX) k

/-- `y`-direction specialization of `colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul`. -/
theorem colSweepF_colRhs_y_eq (g dt dy : ℝ) (a b c dPrime : Fin nk → ℝ)
    (zetaCurr zetaPrevY : ℝ) (k : Fin nk) :
    colSweepF a b c (colRhs g dt dy dPrime (zetaCurr - zetaPrevY)) k =
      colPsi1 a b c dPrime k + colPsi2 g dt dy a b c k * (zetaCurr - zetaPrevY) :=
  colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul g dt dy a b c dPrime (zetaCurr - zetaPrevY) k

/-- Strict negativity of `colPsi2` across all layers whenever `0 < g`, `0 < dt`, `0 < dh`,
`∀ k, a k ≤ 0`, and `∀ k, 0 < colSweepPivot a b c k`. -/
theorem colPsi2_neg {g dt dh : ℝ} {a b c : Fin nk → ℝ}
    (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh) (ha : ∀ k, a k ≤ 0)
    (hpiv : ∀ k, 0 < colSweepPivot a b c k) (k : Fin nk) : colPsi2 g dt dh a b c k < 0 := by
  have hgrav_neg : -g * (dt / dh) < 0 := by
    have hpos : 0 < g * (dt / dh) := mul_pos hg (div_pos hdt hdh)
    linarith
  rcases k with ⟨m, hm⟩; induction m with
  | zero =>
      let k0 : Fin nk := ⟨0, hm⟩
      have hb0 : 0 < b k0 := by
        have hp := hpiv k0; rwa [colSweepPivot_of_val_eq_zero a b c (k := k0) rfl] at hp
      rw [colPsi2_of_val_eq_zero g dt dh a b c (k := k0) rfl]
      exact div_neg_of_neg_of_pos hgrav_neg hb0
  | succ m ih =>
      have hm' : m < nk := Nat.lt_of_succ_lt hm
      let k : Fin nk := ⟨m + 1, hm⟩
      have hprod_nonneg : 0 ≤ a k * colPsi2 g dt dh a b c ⟨m, hm'⟩ :=
        mul_nonneg_of_nonpos_of_nonpos (ha k) (ih hm').le
      rw [colPsi2_of_pos g dt dh a b c (k := k) (Nat.succ_pos m)]
      change (-g * (dt / dh) - a k * colPsi2 g dt dh a b c ⟨m, hm'⟩) / colSweepPivot a b c k < 0
      exact div_neg_of_neg_of_pos (by linarith) (hpiv k)

end DecomposeRhs

/-! ### 5. Backward Sweep, Velocity–Elevation Coupling, and Negative Barotropic Sensitivity -/

section BackwardSweep

variable {nk : ℕ}

/-- Backward-sweep linear recurrence `x_k = psi_k + e_k x_{k+1}` from the bottom layer
(`k.1 + 1 = nk`) upward (`x_{nk} = 0` ghost value below the bed). -/
noncomputable def colBackSweep (e psi : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  psi k + if hk : k.1 + 1 < nk then e k * colBackSweep e psi ⟨k.1 + 1, hk⟩ else 0
termination_by nk - k.1
theorem colBackSweep_def (e psi : Fin nk → ℝ) (k : Fin nk) : colBackSweep e psi k =
    psi k + if hk : k.1 + 1 < nk then e k * colBackSweep e psi ⟨k.1 + 1, hk⟩ else 0 := by
  rw [colBackSweep]
theorem colBackSweep_of_last (e psi : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colBackSweep e psi k = psi k := by
  rw [colBackSweep_def]; split_ifs
  · omega
  · ring
theorem colBackSweep_of_lt (e psi : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 < nk) :
    colBackSweep e psi k = psi k + e k * colBackSweep e psi ⟨k.1 + 1, hk⟩ := by
  rw [colBackSweep_def]; split_ifs; rfl

/-- Explicit-part backward-sweep velocity coefficient `Ω_k^{(1)} = ψ_k^{(1)} + e_k Ω_{k+1}^{(1)}`
with `Ω_{nk+1}^{(1)} = 0`. -/
noncomputable def colOmega1 (a b c dPrime : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  colBackSweep (colSweepE a b c) (colPsi1 a b c dPrime) k
theorem colOmega1_def (a b c dPrime : Fin nk → ℝ) (k : Fin nk) : colOmega1 a b c dPrime k =
    colPsi1 a b c dPrime k +
      if hk : k.1 + 1 < nk then colSweepE a b c k * colOmega1 a b c dPrime ⟨k.1 + 1, hk⟩
      else 0 := colBackSweep_def _ _ k
theorem colOmega1_of_last (a b c dPrime : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colOmega1 a b c dPrime k = colPsi1 a b c dPrime k := colBackSweep_of_last _ _ hk
@[simp, grind =] theorem colOmega1_last (a b c dPrime : Fin (nk + 1) → ℝ) :
    colOmega1 a b c dPrime (Fin.last nk) = colPsi1 a b c dPrime (Fin.last nk) :=
  colOmega1_of_last a b c dPrime (by simp)
theorem colOmega1_of_lt (a b c dPrime : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 < nk) :
    colOmega1 a b c dPrime k =
      colPsi1 a b c dPrime k + colSweepE a b c k * colOmega1 a b c dPrime ⟨k.1 + 1, hk⟩ :=
  colBackSweep_of_lt _ _ hk
@[simp, grind =] theorem colOmega1_castSucc (a b c dPrime : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colOmega1 a b c dPrime k.castSucc = colPsi1 a b c dPrime k.castSucc +
      colSweepE a b c k.castSucc * colOmega1 a b c dPrime k.succ := by
  have hk : k.castSucc.1 + 1 < nk + 1 := by simp [Fin.val_castSucc]
  rw [colOmega1_of_lt a b c dPrime hk]; rfl

/-- Elevation-gradient backward-sweep velocity coefficient
`Ω_k^{(2)} = ψ_k^{(2)} + e_k Ω_{k+1}^{(2)}` with `Ω_{nk+1}^{(2)} = 0`. -/
noncomputable def colOmega2 (g dt dh : ℝ) (a b c : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  colBackSweep (colSweepE a b c) (colPsi2 g dt dh a b c) k
theorem colOmega2_def (g dt dh : ℝ) (a b c : Fin nk → ℝ) (k : Fin nk) :
    colOmega2 g dt dh a b c k = colPsi2 g dt dh a b c k +
      if hk : k.1 + 1 < nk then colSweepE a b c k * colOmega2 g dt dh a b c ⟨k.1 + 1, hk⟩
      else 0 := colBackSweep_def _ _ k
theorem colOmega2_of_last (g dt dh : ℝ) (a b c : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 = nk) :
    colOmega2 g dt dh a b c k = colPsi2 g dt dh a b c k := colBackSweep_of_last _ _ hk
@[simp, grind =] theorem colOmega2_last (g dt dh : ℝ) (a b c : Fin (nk + 1) → ℝ) :
    colOmega2 g dt dh a b c (Fin.last nk) = colPsi2 g dt dh a b c (Fin.last nk) :=
  colOmega2_of_last g dt dh a b c (by simp)
theorem colOmega2_of_lt (g dt dh : ℝ) (a b c : Fin nk → ℝ) {k : Fin nk} (hk : k.1 + 1 < nk) :
    colOmega2 g dt dh a b c k =
      colPsi2 g dt dh a b c k + colSweepE a b c k * colOmega2 g dt dh a b c ⟨k.1 + 1, hk⟩ :=
  colBackSweep_of_lt _ _ hk
@[simp, grind =] theorem colOmega2_castSucc (g dt dh : ℝ) (a b c : Fin (nk + 1) → ℝ) (k : Fin nk) :
    colOmega2 g dt dh a b c k.castSucc = colPsi2 g dt dh a b c k.castSucc +
      colSweepE a b c k.castSucc * colOmega2 g dt dh a b c k.succ := by
  have hk : k.castSucc.1 + 1 < nk + 1 := by simp [Fin.val_castSucc]
  rw [colOmega2_of_lt g dt dh a b c hk]; rfl

private lemma backward_sweep_imp_omega {g dt dh : ℝ} {a b c dPrime u : Fin nk → ℝ} {deltaEta : ℝ}
    (hBi : ∀ k : Fin nk, (colUpperBidiagMatrix (colSweepE a b c) *ᵥ u) k =
      colSweepF a b c (colRhs g dt dh dPrime deltaEta) k) (k : Fin nk) :
    u k = colOmega1 a b c dPrime k + colOmega2 g dt dh a b c k * deltaEta := by
  have hrow := hBi k
  rw [mulVec_colUpperBidiagMatrix_apply, colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul] at hrow
  by_cases hk : k.1 + 1 < nk
  · have hnotEq : k.1 + 1 ≠ nk := hk.ne
    simp only [hnotEq, ↓reduceDIte] at hrow
    have ih := backward_sweep_imp_omega hBi ⟨k.1 + 1, hk⟩
    rw [colOmega1_of_lt a b c dPrime hk, colOmega2_of_lt g dt dh a b c hk]
    linear_combination hrow + colSweepE a b c k * ih
  · have hEq : k.1 + 1 = nk := by omega
    simp only [hEq, ↓reduceDIte, sub_zero] at hrow
    rw [colOmega1_of_last a b c dPrime hEq, colOmega2_of_last g dt dh a b c hEq]
    exact hrow
termination_by nk - k.1

/-- **Backward-sweep velocity–elevation coupling (componentwise form)**: `u` solves
`colUpperBidiagMatrix (colSweepE a b c) *ᵥ u = colSweepF a b c (colRhs g dt dh dPrime deltaEta)`
if and only if `u k = colOmega1 a b c dPrime k + colOmega2 g dt dh a b c k * deltaEta` for all `k`.
-/
theorem colUpperBidiagMatrix_mulVec_eq_iff_omega (g dt dh : ℝ)
    (a b c dPrime : Fin nk → ℝ) (deltaEta : ℝ) (u : Fin nk → ℝ) :
    colUpperBidiagMatrix (colSweepE a b c) *ᵥ u =
        colSweepF a b c (colRhs g dt dh dPrime deltaEta) ↔
      ∀ k : Fin nk, u k = colOmega1 a b c dPrime k + colOmega2 g dt dh a b c k * deltaEta := by
  rw [funext_iff]
  refine ⟨fun hBi k ↦ backward_sweep_imp_omega hBi k, fun hu k ↦ ?_⟩
  rw [mulVec_colUpperBidiagMatrix_apply, colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul, hu k]
  by_cases hkn : k.1 + 1 = nk
  · simp only [hkn, ↓reduceDIte, sub_zero, colOmega1_of_last a b c dPrime hkn,
      colOmega2_of_last g dt dh a b c hkn]
  · have hklt : k.1 + 1 < nk := Nat.lt_of_le_of_ne k.2 hkn
    simp only [hkn, ↓reduceDIte]
    rw [hu ⟨k.1 + 1, hklt⟩, colOmega1_of_lt a b c dPrime hklt,
      colOmega2_of_lt g dt dh a b c hklt]
    ring

/-- **Backward-sweep velocity–elevation coupling (vector form)**: `u` solves the forward-swept
system if and only if `u = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c`. -/
theorem colUpperBidiagMatrix_mulVec_eq_iff_omega_vec (g dt dh : ℝ)
    (a b c dPrime : Fin nk → ℝ) (deltaEta : ℝ) (u : Fin nk → ℝ) :
    colUpperBidiagMatrix (colSweepE a b c) *ᵥ u =
        colSweepF a b c (colRhs g dt dh dPrime deltaEta) ↔
      u = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c := by
  rw [colUpperBidiagMatrix_mulVec_eq_iff_omega, funext_iff]
  exact forall_congr' fun k ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm deltaEta]

/-- **Full tridiagonal double-sweep coupling**: whenever every forward-sweep pivot
`colSweepPivot a b c k` is nonzero, `colTridiagMatrix a b c *ᵥ u = colRhs g dt dh dPrime deltaEta`
holds if and only if `u = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c`. -/
theorem colTridiagMatrix_mulVec_colRhs_iff_omega {a b c : Fin nk → ℝ}
    (hpiv : ∀ k : Fin nk, colSweepPivot a b c k ≠ 0) (g dt dh : ℝ) (dPrime : Fin nk → ℝ)
    (deltaEta : ℝ) (u : Fin nk → ℝ) :
    colTridiagMatrix a b c *ᵥ u = colRhs g dt dh dPrime deltaEta ↔
      u = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c :=
  (colTridiagMatrix_mulVec_eq_iff_colUpperBidiagMatrix hpiv u
    (colRhs g dt dh dPrime deltaEta)).trans
    (colUpperBidiagMatrix_mulVec_eq_iff_omega_vec g dt dh a b c dPrime deltaEta u)

/-- `x`-direction specialization of `colTridiagMatrix_mulVec_colRhs_iff_omega`. -/
theorem colTridiagMatrix_mulVec_colRhs_x_iff_omega {a b c : Fin nk → ℝ}
    (hpiv : ∀ k : Fin nk, colSweepPivot a b c k ≠ 0) (g dt dx : ℝ) (dPrime : Fin nk → ℝ)
    (zetaCurr zetaPrevX : ℝ) (uNext : Fin nk → ℝ) :
    colTridiagMatrix a b c *ᵥ uNext = colRhs g dt dx dPrime (zetaCurr - zetaPrevX) ↔
      uNext = colOmega1 a b c dPrime + (zetaCurr - zetaPrevX) • colOmega2 g dt dx a b c :=
  colTridiagMatrix_mulVec_colRhs_iff_omega hpiv g dt dx dPrime (zetaCurr - zetaPrevX) uNext

/-- `y`-direction specialization of `colTridiagMatrix_mulVec_colRhs_iff_omega`. -/
theorem colTridiagMatrix_mulVec_colRhs_y_iff_omega {a b c : Fin nk → ℝ}
    (hpiv : ∀ k : Fin nk, colSweepPivot a b c k ≠ 0) (g dt dy : ℝ) (dPrime : Fin nk → ℝ)
    (zetaCurr zetaPrevY : ℝ) (vNext : Fin nk → ℝ) :
    colTridiagMatrix a b c *ᵥ vNext = colRhs g dt dy dPrime (zetaCurr - zetaPrevY) ↔
      vNext = colOmega1 a b c dPrime + (zetaCurr - zetaPrevY) • colOmega2 g dt dy a b c :=
  colTridiagMatrix_mulVec_colRhs_iff_omega hpiv g dt dy dPrime (zetaCurr - zetaPrevY) vNext

/-- **End-to-end physical water-column momentum–elevation coupling**: under `0 < dt`, `0 < dz k`,
`0 < dzFace f`, and `0 ≤ nuFace f`, `uNext` satisfies the discretized column momentum equations if
and only if `uNext = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c`. -/
theorem colMomentumDiscretization_iff_omega {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hdt : 0 < dt) (hdz : ∀ k, 0 < dz k)
    (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ) (uNext : Fin nk → ℝ) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    let b := colDiag a c
    let dPrime := colExplicitRhs dt dz uCurr explicitTerm tauW tauB
    colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
        uNext ↔
      uNext = colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c := by
  dsimp only
  have hpiv : ∀ k, colSweepPivot (colSubDiag dt dz dzFace nuFace)
      (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
      (colSuperDiag dt dz dzFace nuFace) k ≠ 0 :=
    fun k ↦ (colSweepPivot_and_colSweepE_colSubDiag hdt.le hdz hdzF hnu k).2.1
  exact (colMomentumDiscretization_iff_mulVec hdt.ne' dz dzFace nuFace uCurr explicitTerm
    tauW tauB deltaEta uNext).trans
    (colTridiagMatrix_mulVec_colRhs_iff_omega hpiv g dt dh _ deltaEta uNext)

/-- Depth-integrated horizontal volume flux identity along a vertical column. -/
@[grind =] theorem dotProduct_colOmega_profile (g dt dh : ℝ)
    (dz a b c dPrime : Fin nk → ℝ) (deltaEta : ℝ) :
    dz ⬝ᵥ (colOmega1 a b c dPrime + deltaEta • colOmega2 g dt dh a b c) =
      dz ⬝ᵥ colOmega1 a b c dPrime + (dz ⬝ᵥ colOmega2 g dt dh a b c) * deltaEta := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Backward-sweep preservation of strict negativity from `colPsi2 < 0` and `0 ≤ colSweepE`. -/
theorem colOmega2_neg_of_psi2_neg {g dt dh : ℝ} {a b c : Fin nk → ℝ}
    (hpsi : ∀ k, colPsi2 g dt dh a b c k < 0) (he : ∀ k, 0 ≤ colSweepE a b c k) (k : Fin nk) :
    colOmega2 g dt dh a b c k < 0 := by
  by_cases hk : k.1 + 1 < nk
  · have hnext := colOmega2_neg_of_psi2_neg hpsi he ⟨k.1 + 1, hk⟩
    have hmul := mul_nonpos_of_nonneg_of_nonpos (he k) hnext.le
    rw [colOmega2_of_lt g dt dh a b c hk]; linarith [hpsi k]
  · have hlast : k.1 + 1 = nk := by omega
    rw [colOmega2_of_last g dt dh a b c hlast]; exact hpsi k
termination_by nk - k.1

/-- Strict negativity of `colOmega2` under `0 < g`, `0 < dt`, `0 < dh`, `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem colOmega2_neg_of_nonpos {g dt dh : ℝ} {a b c : Fin nk → ℝ}
    (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0) (hb : ∀ k, b k = 1 - (a k + c k)) (k : Fin nk) :
    colOmega2 g dt dh a b c k < 0 :=
  colOmega2_neg_of_psi2_neg (colPsi2_neg hg hdt hdh ha (colSweepPivot_pos ha hc hb))
    (colSweepE_nonneg ha hc hb) k

/-- **Strict negativity of `colOmega2` on physical water columns**. -/
theorem colOmega2_neg {g dt dh : ℝ} {dz : Fin nk → ℝ} {dzFace nuFace : Fin (nk + 1) → ℝ}
    (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh) (hdz : ∀ k, 0 < dz k)
    (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f) (k : Fin nk) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    colOmega2 g dt dh a (colDiag a c) c k < 0 :=
  colOmega2_neg_of_nonpos hg hdt hdh (colSubDiag_nonpos hdt.le hdz hdzF hnu)
    (colSuperDiag_nonpos hdt.le hdz hdzF hnu) (fun _ ↦ rfl) k

/-- Strict negativity of `dz ⬝ᵥ colOmega2` for `0 < nk` under `a k ≤ 0`, `c k ≤ 0`,
`b k = 1 - (a k + c k)`. -/
theorem dotProduct_dz_colOmega2_neg_of_nonpos (hnk : 0 < nk) {g dt dh : ℝ}
    {dz a b c : Fin nk → ℝ} (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (hdz : ∀ k, 0 < dz k) (ha : ∀ k, a k ≤ 0) (hc : ∀ k, c k ≤ 0)
    (hb : ∀ k, b k = 1 - (a k + c k)) : dz ⬝ᵥ colOmega2 g dt dh a b c < 0 :=
  Finset.sum_neg (fun k _ ↦ mul_neg_of_pos_of_neg (hdz k)
    (colOmega2_neg_of_nonpos hg hdt hdh ha hc hb k)) ⟨⟨0, hnk⟩, Finset.mem_univ _⟩

/-- **Strict negativity of `dz ⬝ᵥ colOmega2` on nonempty physical water columns (`0 < nk`)**. -/
theorem dotProduct_dz_colOmega2_neg (hnk : 0 < nk) {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (hdz : ∀ k, 0 < dz k) (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    dz ⬝ᵥ colOmega2 g dt dh a (colDiag a c) c < 0 :=
  dotProduct_dz_colOmega2_neg_of_nonpos hnk hg hdt hdh hdz
    (colSubDiag_nonpos hdt.le hdz hdzF hnu) (colSuperDiag_nonpos hdt.le hdz hdzF hnu) (fun _ ↦ rfl)

/-- **Strict positivity of barotropic face conductance**
`0 < -(dt / dh) * (dz ⬝ᵥ colOmega2 g dt dh a (colDiag a c) c)` on nonempty physical columns. -/
theorem neg_div_mul_dotProduct_dz_colOmega2_pos (hnk : 0 < nk) {g dt dh : ℝ}
    {dz : Fin nk → ℝ} {dzFace nuFace : Fin (nk + 1) → ℝ} (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (hdz : ∀ k, 0 < dz k) (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f) :
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    0 < -(dt / dh) * (dz ⬝ᵥ colOmega2 g dt dh a (colDiag a c) c) := by
  dsimp only
  have hdot := dotProduct_dz_colOmega2_neg hnk hg hdt hdh hdz hdzF hnu
  have hdiv : 0 < dt / dh := div_pos hdt hdh
  nlinarith

/-! #### Inviscid specialization (`nuFace = 0`) and multi-layer viscous witness -/

@[simp, grind =] theorem colSubDiag_zero_nuFace (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace : Fin (nk + 1) → ℝ) : colSubDiag dt dz dzFace 0 = 0 := by ext k; simp
@[simp, grind =] theorem colSuperDiag_zero_nuFace (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace : Fin (nk + 1) → ℝ) : colSuperDiag dt dz dzFace 0 = 0 := by ext k; simp
@[simp, grind =] theorem colDiag_zero_zero : colDiag (0 : Fin nk → ℝ) 0 = fun _ ↦ 1 := by
  ext k; simp
@[simp, grind =] theorem colSweepPivot_zero_offDiag :
    colSweepPivot (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 = fun _ ↦ 1 := by
  ext k; rw [colSweepPivot_def]; simp
@[simp, grind =] theorem colSweepE_zero_offDiag :
    colSweepE (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 = 0 := by ext k; rw [colSweepE_def]; simp
@[simp, grind =] theorem colSweepF_zero_offDiag (d : Fin nk → ℝ) :
    colSweepF (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 d = d := by ext k; rw [colSweepF_def]; simp
@[simp, grind =] theorem colPsi1_zero_offDiag (dPrime : Fin nk → ℝ) :
    colPsi1 (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 dPrime = dPrime := colSweepF_zero_offDiag dPrime
@[simp, grind =] theorem colPsi2_zero_offDiag (g dt dh : ℝ) :
    colPsi2 g dt dh (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 = fun _ ↦ -g * (dt / dh) :=
  colSweepF_zero_offDiag _
@[simp, grind =] theorem colOmega1_zero_offDiag (dPrime : Fin nk → ℝ) :
    colOmega1 (0 : Fin nk → ℝ) (fun _ ↦ 1) 0 dPrime = dPrime := by
  ext k; rw [colOmega1_def]; simp

/-- **Inviscid specialization (`nuFace = 0`)**: `colOmega2` collapses to the depth-uniform
barotropic sensitivity `fun _ ↦ -g * (dt / dh)`. -/
theorem colOmega2_zero_nuFace (g dt dh : ℝ) (dz : Fin nk → ℝ) (dzFace : Fin (nk + 1) → ℝ) :
    let a := colSubDiag dt dz dzFace 0
    let c := colSuperDiag dt dz dzFace 0
    colOmega2 g dt dh a (colDiag a c) c = fun _ ↦ -g * (dt / dh) := by
  dsimp only
  rw [colSubDiag_zero_nuFace, colSuperDiag_zero_nuFace, colDiag_zero_zero]
  ext k; rw [colOmega2_def]; simp

/-- In the inviscid limit `nuFace = 0`, `dz ⬝ᵥ colOmega2 = -g * (dt / dh) * ∑ k, dz k`. -/
theorem dotProduct_dz_colOmega2_zero_nuFace (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace : Fin (nk + 1) → ℝ) :
    let a := colSubDiag dt dz dzFace 0
    let c := colSuperDiag dt dz dzFace 0
    dz ⬝ᵥ colOmega2 g dt dh a (colDiag a c) c = -g * (dt / dh) * ∑ k : Fin nk, dz k := by
  dsimp only; rw [colOmega2_zero_nuFace]
  simp only [dotProduct, ← Finset.sum_mul, mul_comm]

/-- Concrete non-degenerate three-layer (`nk = 3`) viscous ocean-column witness (`g = 9.81`,
`dt = 2`, `dh = 50`, `dz = ![2, 2, 2]`, `dzFace = ![1, 2, 2, 1]`,
`nuFace = ![0, 3/100, 3/100, 0]`, `tauW = 1/10`, `tauB = 1/20`) satisfying nontrivial viscous
off-diagonal coupling, strict row diagonal dominance, strict negativity of `colOmega2`, positive
conductance, and exact three-layer momentum balance. -/
theorem threeLayer_viscous_column_witness :
    let g : ℝ := 981 / 100; let dt : ℝ := 2; let dh : ℝ := 50
    let dz : Fin 3 → ℝ := ![2, 2, 2]
    let dzFace : Fin 4 → ℝ := ![1, 2, 2, 1]
    let nuFace : Fin 4 → ℝ := ![0, 3 / 100, 3 / 100, 0]
    let uCurr : Fin 3 → ℝ := ![1 / 5, 1 / 10, 1 / 20]
    let explicitTerm : Fin 3 → ℝ := ![1 / 100, 0, -1 / 100]
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    let b := colDiag a c
    let dPrime := colExplicitRhs dt dz uCurr explicitTerm (1 / 10) (1 / 20)
    let uNext := colOmega1 a b c dPrime + (1 / 1000 : ℝ) • colOmega2 g dt dh a b c
    a 1 < 0 ∧ c 0 < 0 ∧ (colTridiagMatrix a b c).IsStrictlyRowDiagDominant ∧
      (∀ k : Fin 3, colOmega2 g dt dh a b c k < 0) ∧
      0 < -(dt / dh) * (dz ⬝ᵥ colOmega2 g dt dh a b c) ∧
      colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm (1 / 10) (1 / 20)
        (1 / 1000) uNext := by
  dsimp only
  have hdt : (0 : ℝ) < 2 := by norm_num
  have hdz : ∀ k : Fin 3, (0 : ℝ) < (![2, 2, 2] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  have hdzF : ∀ f : Fin 4, (0 : ℝ) < (![1, 2, 2, 1] : Fin 4 → ℝ) f := fun f ↦ by
    fin_cases f <;> norm_num
  have hnu : ∀ f : Fin 4, (0 : ℝ) ≤ (![0, 3 / 100, 3 / 100, 0] : Fin 4 → ℝ) f := fun f ↦ by
    fin_cases f <;> norm_num
  refine ⟨by simp; norm_num, by simp; norm_num,
    (isStrictlyRowDiagDominant_colSubDiag hdt.le hdz hdzF hnu).2.1,
    colOmega2_neg (by norm_num) hdt (by norm_num) hdz hdzF hnu,
    neg_div_mul_dotProduct_dz_colOmega2_pos (by decide) (by norm_num) hdt (by norm_num)
      hdz hdzF hnu,
    (colMomentumDiscretization_iff_omega hdt hdz hdzF hnu _ _ _ _ _ _).mpr rfl⟩

end BackwardSweep

/-! ### 6. Per-Column $O(n_k)$ Arithmetic Operation Complexity -/

section ColumnComplexity

/-- Per-layer arithmetic operation count for `colSubDiag` (4), `colSuperDiag` (4), `colDiag` (2),
and `colExplicitRhs` (2). -/
@[expose] def colLayerCoeffOps : ℕ := 12
/-- Per-layer arithmetic operation count for `colSweepPivot` (2) and `colSweepE` (2). -/
@[expose] def colLayerSweepEOps : ℕ := 4
/-- Per-layer arithmetic operation count for `colPsi1` (3) and `colPsi2` (3). -/
@[expose] def colLayerPsiOps : ℕ := 6
/-- Per-layer arithmetic operation count for `colOmega1` (2) and `colOmega2` (2). -/
@[expose] def colLayerOmegaOps : ℕ := 4
/-- Per-layer arithmetic operation count for accumulating `dz ⬝ᵥ colOmega1` (2) and
`dz ⬝ᵥ colOmega2` (2). -/
@[expose] def colLayerDepthDotOps : ℕ := 4

/-- Worst-case per-layer floating-point operation upper bound across all stages at layer
`k : Fin nk` (certified against the instrumented iterative implementation `colCouplingIter` in
`Papers.arxiv_2408_00990.CouplingComplexity`). -/
@[expose] def colLayerCouplingOpCount {nk : ℕ} (_k : Fin nk) : ℕ :=
  colLayerCoeffOps + colLayerSweepEOps + colLayerPsiOps + colLayerOmegaOps + colLayerDepthDotOps

/-- Worst-case per-column arithmetic operation upper bound `colCouplingOpCount nk = 30 * nk` across
all `nk` vertical layers; see `colCouplingIter_ops_le_colCouplingOpCount` and
`colCouplingOpCount_eq_colCouplingIter_ops_add` in `Papers.arxiv_2408_00990.CouplingComplexity`
for the formal link to the instrumented iterative double-sweep (`30 * nk - 11` ops for `0 < nk`).
-/
def colCouplingOpCount (nk : ℕ) : ℕ := ∑ k : Fin nk, colLayerCouplingOpCount k
theorem colCouplingOpCount_def (nk : ℕ) :
    colCouplingOpCount nk = ∑ k : Fin nk, colLayerCouplingOpCount k := by rfl

/-- Exact closed-form linear operation count: `colCouplingOpCount nk = 30 * nk`. -/
@[simp, grind =] theorem colCouplingOpCount_eq (nk : ℕ) : colCouplingOpCount nk = 30 * nk := by
  simp only [colCouplingOpCount_def, colLayerCouplingOpCount, colLayerCoeffOps, colLayerSweepEOps,
    colLayerPsiOps, colLayerOmegaOps, colLayerDepthDotOps, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **Linear $O(n_k)$ per-column complexity**: `(colCouplingOpCount nk : ℝ) =O[Filter.atTop] nk`. -/
theorem colCouplingOpCount_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun nk : ℕ ↦ (colCouplingOpCount nk : ℝ)) (fun nk : ℕ ↦ (nk : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 30 (Filter.Eventually.of_forall fun nk ↦ ?_)
  simp [colCouplingOpCount_eq]

/-- **Sharp $\Theta(n_k)$ linear complexity** along `Filter.atTop`. -/
theorem colCouplingOpCount_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun nk : ℕ ↦ (colCouplingOpCount nk : ℝ)) (fun nk : ℕ ↦ (nk : ℝ)) := by
  refine ⟨colCouplingOpCount_isBigO,
    Asymptotics.IsBigO.of_bound (1 / 30 : ℝ) (Filter.Eventually.of_forall fun nk ↦ ?_)⟩
  simp only [colCouplingOpCount_eq, Nat.cast_mul, Nat.cast_ofNat, Real.norm_natCast,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 30 * (nk : ℝ))]
  linarith

/-- Strict asymptotic dominance over quadratic-or-higher matrix-inversion coupling:
`(colCouplingOpCount nk : ℝ) =o[Filter.atTop] (nk : ℝ) ^ 2`. -/
theorem colCouplingOpCount_isLittleO_sq :
    Asymptotics.IsLittleO Filter.atTop
      (fun nk : ℕ ↦ (colCouplingOpCount nk : ℝ)) (fun nk : ℕ ↦ (nk : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (30 / c)
  refine Filter.eventually_atTop.mpr ⟨N, fun nk hnk ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (nk : ℝ) :=
    (div_pos (by norm_num : (0 : ℝ) < 30) hc).trans_le (hN.le.trans (Nat.cast_le.mpr hnk))
  have h30 : (30 : ℝ) ≤ c * (nk : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp (hN.le.trans (Nat.cast_le.mpr hnk))
  simp only [colCouplingOpCount_eq, Nat.cast_mul, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 30 * (nk : ℝ)),
    Real.norm_of_nonneg (sq_nonneg (nk : ℝ))]
  calc
    30 * (nk : ℝ) ≤ (c * (nk : ℝ)) * (nk : ℝ) := mul_le_mul_of_nonneg_right h30 hN_pos.le
    _ = c * (nk : ℝ) ^ 2 := by ring

end ColumnComplexity

end Papers.arxiv_2408_00990
