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
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2408_00990.VerticalSweep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Five-Diagonal Free-Surface Solver and 3D Velocity Recovery on Staggered Ocean Grids

This module formalizes under standard Lean axioms the horizontal staggered-grid coupling of the
vertical double-sweep momentum equations with the depth-integrated continuity equation, the
structural analysis and Conjugate Gradient solvability of the resulting five-diagonal linear
equation for free-surface elevations, and the three-dimensional horizontal and vertical velocity
recovery of Shahabi and Ghiassi (`arXiv:2408.00990v1`).

## Main declarations

- **Staggered grid & continuity**: `IsInteriorXFace`, `IsBoundaryXFace`, `IsInteriorYFace`,
  `IsBoundaryYFace`, `leftXCell`, `rightXCell`, `botYCell`, `topYCell`, `IsImpermeableXBoundary`,
  `IsImpermeableYBoundary`, `cellDepthContinuityEq`, `IsDiscreteDepthContinuity`,
  `sum_etaNext_eq_sum_etaCurr_of_zero_boundary_flux`,
  `sum_etaNext_eq_sum_etaCurr_of_isDiscreteDepthContinuity`.
- **Five-diagonal matrix & exact substitution**: `fiveDiagStencilMatrix`, `physColOmega1`,
  `physColOmega2`, `physFaceConductance`, `fiveDiagOmegaMatrix`, `fiveDiagOmegaRhs`,
  `fiveDiagMatrix`, `fiveDiagRhs`, `physFaceConductance_pos`,
  `isDiscreteDepthContinuity_iff_fiveDiagOmegaMatrix_mulVec`,
  `isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec`,
  `fiveDiagMatrix_mulVec_eq_rhs_interior_iff`.
- **Sparsity, symmetry, diagonal dominance, SPD & Conjugate Gradient**:
  `fiveDiagMatrix_apply_eq_zero_of_l1Dist_gt_one`, `isSymm_fiveDiagMatrix`,
  `isHermitian_fiveDiagMatrix`, `one_le_rowDomMargin_fiveDiagMatrix`,
  `isStrictlyRowDiagDominant_fiveDiagMatrix`, `isStrictlyColDiagDominant_fiveDiagMatrix`,
  `norm_inv_fiveDiagMatrix_mulVec_le`, `dotProduct_fiveDiagMatrix_mulVec_eq`,
  `posDef_fiveDiagMatrix`, `existsUnique_fiveDiagMatrix_mulVec_eq`,
  `cgIterate_fiveDiagMatrix_eq_exact`, `energyNorm_cgIterate_fiveDiagMatrix_le_chebyshev`.
- **Coupled ocean step, vertical velocity & 3D witness**: `recoverHorizVelX`, `recoverHorizVelY`,
  `IsCoupledOceanStep`, `existsUnique_coupledOceanStep`, `cellHorizDiv`, `IsCellVertContinuity`,
  `IsColumnVertContinuity`, `reconstructVertVel`, `existsUnique_columnVertContinuity`,
  `reconstructVertVel_zero_eq_eta_diff_div_dt`, `IsCellVertContinuityPrinted`,
  `reconstructVertVelPrinted`, `reconstructVertVelPrinted_sign_discrepancy_witness`,
  `twoByTwoByTwo_viscous_basin_witness`.

## Source correspondence

- `source.tex` (`arXiv:2408.00990v1`):
  - Section 3, Eq. (32) (lines 455–463): `cellDepthContinuityEq`, `IsDiscreteDepthContinuity`,
    `sum_etaNext_eq_sum_etaCurr_of_isDiscreteDepthContinuity`.
  - Section 3, Eq. (33) (lines 465–475): `fiveDiagMatrix`, `fiveDiagRhs`, `physFaceConductance_pos`,
    `isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec`,
    `fiveDiagMatrix_mulVec_eq_rhs_interior_iff`.
  - Section 3, structural properties and Conjugate Gradient solvability (line 476):
    `fiveDiagMatrix_apply_eq_zero_of_l1Dist_gt_one`, `isSymm_fiveDiagMatrix`,
    `isStrictlyRowDiagDominant_fiveDiagMatrix`, `isStrictlyColDiagDominant_fiveDiagMatrix`,
    `norm_inv_fiveDiagMatrix_mulVec_le`, `dotProduct_fiveDiagMatrix_mulVec_eq`,
    `posDef_fiveDiagMatrix`, `cgIterate_fiveDiagMatrix_eq_exact`,
    `energyNorm_cgIterate_fiveDiagMatrix_le_chebyshev`.
  - Section 3, Steps 1–5 (lines 478–485) & Section 3.4, Eq. (34) (lines 487–496):
    `IsCoupledOceanStep`, `existsUnique_coupledOceanStep`, `reconstructVertVel`,
    `existsUnique_columnVertContinuity`, `reconstructVertVel_zero_eq_eta_diff_div_dt`,
    `reconstructVertVelPrinted_sign_discrepancy_witness`, `twoByTwoByTwo_viscous_basin_witness`.

## Formalization Notes

In `arXiv:2408.00990v1` (lines 459–496): (1) Eq. (32) prints $\mathbf{U}_{i,j\pm 1/2}$ in the
$y$-flux difference where Eqs. (31) and (33) use the staggered $y$-face velocity
$\mathbf{V}_{i,j\pm 1/2}$; (2) with layers ordered top-to-bottom ($k = 1$ at the surface to
$k = n_k$ at the bed) and upward $z$ as in Eqs. (3)–(5), $\partial w / \partial z$ across cell $k$
is $(w_{k-1/2}^{n+1} - w_{k+1/2}^{n+1}) / \Delta z_k$, whereas Eq. (34) prints
$(w_{k+1/2}^{n+1} - w_{k-1/2}^{n+1}) / \Delta z_{i,k}$, yielding surface vertical velocity
$-(\zeta^{n+1} - \zeta^n)/\Delta t$ instead of $+(\zeta^{n+1} - \zeta^n)/\Delta t$
(`reconstructVertVelPrinted_sign_discrepancy_witness`); and (3) lines 480–484 cite Eqs. (21)–(22),
(25), (29), (32), and (36) in place of Eqs. (18)–(19), (22), (26a)–(26c), (29a)–(29b), and (33).
-/

public section

namespace Papers.arxiv_2408_00990

open scoped Matrix

/-! ### 1. Staggered 3D Rectangular Grid and Discretized Depth-Integrated Continuity -/

section StaggeredContinuity

variable {ni nj nk : ℕ}

/-- Staggered $x$-face `f : Fin (ni + 1) × Fin nj` strictly inside the basin (`0 < f.1.1 < ni`). -/
@[expose] def IsInteriorXFace (f : Fin (ni + 1) × Fin nj) : Prop := 0 < f.1.1 ∧ f.1.1 < ni
theorem isInteriorXFace_def (f : Fin (ni + 1) × Fin nj) :
    IsInteriorXFace f ↔ 0 < f.1.1 ∧ f.1.1 < ni := Iff.rfl
@[simp, grind =] theorem isInteriorXFace_iff {f : Fin (ni + 1) × Fin nj} :
    IsInteriorXFace f ↔ 0 < f.1.1 ∧ f.1.1 < ni := Iff.rfl
instance instDecidableIsInteriorXFace (f : Fin (ni + 1) × Fin nj) : Decidable (IsInteriorXFace f) :=
  inferInstanceAs (Decidable (0 < f.1.1 ∧ f.1.1 < ni))

/-- Staggered $x$-face `f : Fin (ni + 1) × Fin nj` on the west (`0`) or east (`ni`) wall. -/
@[expose] def IsBoundaryXFace (f : Fin (ni + 1) × Fin nj) : Prop := f.1.1 = 0 ∨ f.1.1 = ni
theorem isBoundaryXFace_def (f : Fin (ni + 1) × Fin nj) :
    IsBoundaryXFace f ↔ f.1.1 = 0 ∨ f.1.1 = ni := Iff.rfl
@[simp, grind =] theorem isBoundaryXFace_iff {f : Fin (ni + 1) × Fin nj} :
    IsBoundaryXFace f ↔ f.1.1 = 0 ∨ f.1.1 = ni := Iff.rfl
instance instDecidableIsBoundaryXFace (f : Fin (ni + 1) × Fin nj) : Decidable (IsBoundaryXFace f) :=
  inferInstanceAs (Decidable (f.1.1 = 0 ∨ f.1.1 = ni))

/-- Every staggered $x$-face is exclusively either an interior $x$-face or a boundary $x$-face. -/
theorem isBoundaryXFace_iff_not_isInteriorXFace (f : Fin (ni + 1) × Fin nj) :
    IsBoundaryXFace f ↔ ¬ IsInteriorXFace f := by
  have := f.1.2; simp only [isBoundaryXFace_iff, isInteriorXFace_iff]; omega

/-- Staggered $y$-face `f : Fin ni × Fin (nj + 1)` strictly inside the basin (`0 < f.2.1 < nj`). -/
@[expose] def IsInteriorYFace (f : Fin ni × Fin (nj + 1)) : Prop := 0 < f.2.1 ∧ f.2.1 < nj
theorem isInteriorYFace_def (f : Fin ni × Fin (nj + 1)) :
    IsInteriorYFace f ↔ 0 < f.2.1 ∧ f.2.1 < nj := Iff.rfl
@[simp, grind =] theorem isInteriorYFace_iff {f : Fin ni × Fin (nj + 1)} :
    IsInteriorYFace f ↔ 0 < f.2.1 ∧ f.2.1 < nj := Iff.rfl
instance instDecidableIsInteriorYFace (f : Fin ni × Fin (nj + 1)) : Decidable (IsInteriorYFace f) :=
  inferInstanceAs (Decidable (0 < f.2.1 ∧ f.2.1 < nj))

/-- Staggered $y$-face `f : Fin ni × Fin (nj + 1)` on the south (`0`) or north (`nj`) wall. -/
@[expose] def IsBoundaryYFace (f : Fin ni × Fin (nj + 1)) : Prop := f.2.1 = 0 ∨ f.2.1 = nj
theorem isBoundaryYFace_def (f : Fin ni × Fin (nj + 1)) :
    IsBoundaryYFace f ↔ f.2.1 = 0 ∨ f.2.1 = nj := Iff.rfl
@[simp, grind =] theorem isBoundaryYFace_iff {f : Fin ni × Fin (nj + 1)} :
    IsBoundaryYFace f ↔ f.2.1 = 0 ∨ f.2.1 = nj := Iff.rfl
instance instDecidableIsBoundaryYFace (f : Fin ni × Fin (nj + 1)) : Decidable (IsBoundaryYFace f) :=
  inferInstanceAs (Decidable (f.2.1 = 0 ∨ f.2.1 = nj))

/-- Every staggered $y$-face is exclusively either an interior $y$-face or a boundary $y$-face. -/
theorem isBoundaryYFace_iff_not_isInteriorYFace (f : Fin ni × Fin (nj + 1)) :
    IsBoundaryYFace f ↔ ¬ IsInteriorYFace f := by
  have := f.2.2; simp only [isBoundaryYFace_iff, isInteriorYFace_iff]; omega

/-- West (`i - 1, j`) cell adjacent to an interior $x$-face `f : Fin (ni + 1) × Fin nj`. -/
@[expose] def leftXCell (f : Fin (ni + 1) × Fin nj) (hf : IsInteriorXFace f) : Fin ni × Fin nj :=
  (⟨f.1.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩, f.2)
theorem leftXCell_def (f : Fin (ni + 1) × Fin nj) (hf : IsInteriorXFace f) :
    leftXCell f hf = (⟨f.1.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩, f.2) := rfl

/-- East (`i, j`) cell adjacent to an interior $x$-face `f : Fin (ni + 1) × Fin nj`. -/
@[expose] def rightXCell (f : Fin (ni + 1) × Fin nj) (hf : IsInteriorXFace f) : Fin ni × Fin nj :=
  (⟨f.1.1, hf.2⟩, f.2)
theorem rightXCell_def (f : Fin (ni + 1) × Fin nj) (hf : IsInteriorXFace f) :
    rightXCell f hf = (⟨f.1.1, hf.2⟩, f.2) := rfl

/-- South (`i, j - 1`) cell adjacent to an interior $y$-face `f : Fin ni × Fin (nj + 1)`. -/
@[expose] def botYCell (f : Fin ni × Fin (nj + 1)) (hf : IsInteriorYFace f) : Fin ni × Fin nj :=
  (f.1, ⟨f.2.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩)
theorem botYCell_def (f : Fin ni × Fin (nj + 1)) (hf : IsInteriorYFace f) :
    botYCell f hf = (f.1, ⟨f.2.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩) := rfl

/-- North (`i, j`) cell adjacent to an interior $y$-face `f : Fin ni × Fin (nj + 1)`. -/
@[expose] def topYCell (f : Fin ni × Fin (nj + 1)) (hf : IsInteriorYFace f) : Fin ni × Fin nj :=
  (f.1, ⟨f.2.1, hf.2⟩)
theorem topYCell_def (f : Fin ni × Fin (nj + 1)) (hf : IsInteriorYFace f) :
    topYCell f hf = (f.1, ⟨f.2.1, hf.2⟩) := rfl

/-- Impermeable normal-velocity boundary condition `uNext f = 0` on outer west/east $x$-walls. -/
def IsImpermeableXBoundary (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) : Prop :=
  ∀ f : Fin (ni + 1) × Fin nj, IsBoundaryXFace f → uNext f = 0
theorem isImpermeableXBoundary_def (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) :
    IsImpermeableXBoundary uNext ↔ ∀ f, IsBoundaryXFace f → uNext f = 0 := Iff.rfl
@[simp, grind =] theorem isImpermeableXBoundary_iff {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} :
    IsImpermeableXBoundary uNext ↔ ∀ f, IsBoundaryXFace f → uNext f = 0 := Iff.rfl

/-- Impermeable normal-velocity boundary condition `vNext f = 0` on outer south/north $y$-walls. -/
def IsImpermeableYBoundary (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) : Prop :=
  ∀ f : Fin ni × Fin (nj + 1), IsBoundaryYFace f → vNext f = 0
theorem isImpermeableYBoundary_def (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    IsImpermeableYBoundary vNext ↔ ∀ f, IsBoundaryYFace f → vNext f = 0 := Iff.rfl
@[simp, grind =] theorem isImpermeableYBoundary_iff {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ} :
    IsImpermeableYBoundary vNext ↔ ∀ f, IsBoundaryYFace f → vNext f = 0 := Iff.rfl

/-- Discretized depth-integrated continuity balance at horizontal cell `p = (i, j)`. -/
def cellDepthContinuityEq (dt dx dy : ℝ)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (p : Fin ni × Fin nj) : Prop :=
  (etaNext p - etaCurr p) / dt +
    (dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) -
      dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx +
    (dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) -
      dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy = 0
theorem cellDepthContinuityEq_def (dt dx dy : ℝ)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (p : Fin ni × Fin nj) :
    cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p ↔
      (etaNext p - etaCurr p) / dt +
        (dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) -
          dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx +
        (dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) -
          dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy = 0 := Iff.rfl
@[simp, grind =] theorem cellDepthContinuityEq_iff {dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {p : Fin ni × Fin nj} :
    cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p ↔
      (etaNext p - etaCurr p) / dt +
        (dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) -
          dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx +
        (dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) -
          dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy = 0 := Iff.rfl

/-- Basin-wide discretized depth-integrated continuity across all cells `p : Fin ni × Fin nj`. -/
def IsDiscreteDepthContinuity (dt dx dy : ℝ)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    Prop := ∀ p, cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p
theorem isDiscreteDepthContinuity_def (dt dx dy : ℝ)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext ↔
      ∀ p, cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p := Iff.rfl
@[simp, grind =] theorem isDiscreteDepthContinuity_iff {dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ} :
    IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext ↔
      ∀ p, cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p := Iff.rfl

private lemma sum_fin_succ_sub_castSucc :
    ∀ {n : ℕ} (F : Fin (n + 2) → ℝ),
      (∑ i : Fin (n + 1), (F i.succ - F i.castSucc)) = F (Fin.last (n + 1)) - F 0
  | 0, F => by simp
  | n + 1, F => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_succ_sub_castSucc (fun i : Fin (n + 2) ↦ F i.castSucc)
      have hsucc : (fun i : Fin (n + 1) ↦ F i.castSucc.succ - F i.castSucc.castSucc) =
          fun i : Fin (n + 1) ↦ F i.succ.castSucc - F i.castSucc.castSucc := by
        ext i; rw [Fin.succ_castSucc]
      rw [hsucc, ih]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring

private lemma sum_fin_succ_sub_castSucc_eq_zero {n : ℕ} (F : Fin (n + 1) → ℝ)
    (h0 : F 0 = 0) (hlast : F (Fin.last n) = 0) :
    (∑ i : Fin n, (F i.succ - F i.castSucc)) = 0 := by
  cases n with
  | zero => simp
  | succ m => rw [sum_fin_succ_sub_castSucc F, hlast, h0, sub_zero]

/-- **Discrete global volume conservation (flux-boundary form)**: if depth-integrated normal fluxes
vanish on all four outer basin walls and `dt ≠ 0`, then `IsDiscreteDepthContinuity` conserves the
total free-surface elevation sum `∑ p, etaNext p = ∑ p, etaCurr p`. -/
theorem sum_etaNext_eq_sum_etaCurr_of_zero_boundary_flux {dt dx dy : ℝ} (hdt : dt ≠ 0)
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    (hCont : IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext)
    (hx0 : ∀ j : Fin nj, dzX (0, j) ⬝ᵥ uNext (0, j) = 0)
    (hxLast : ∀ j : Fin nj, dzX (Fin.last ni, j) ⬝ᵥ uNext (Fin.last ni, j) = 0)
    (hy0 : ∀ i : Fin ni, dzY (i, 0) ⬝ᵥ vNext (i, 0) = 0)
    (hyLast : ∀ i : Fin ni, dzY (i, Fin.last nj) ⬝ᵥ vNext (i, Fin.last nj) = 0) :
    (∑ p : Fin ni × Fin nj, etaNext p) = ∑ p : Fin ni × Fin nj, etaCurr p := by
  have hsum0 : (∑ p : Fin ni × Fin nj, ((etaNext p - etaCurr p) / dt +
      (dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) -
        dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx +
      (dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) -
        dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ hCont p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum0
  have hxSum : (∑ p : Fin ni × Fin nj, (dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) -
      dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx) = 0 := by
    rw [← Finset.sum_div, Fintype.sum_prod_type_right]
    simp [fun j ↦ sum_fin_succ_sub_castSucc_eq_zero (fun f ↦ dzX (f, j) ⬝ᵥ uNext (f, j))
      (hx0 j) (hxLast j)]
  have hySum : (∑ p : Fin ni × Fin nj, (dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) -
      dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy) = 0 := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp [fun i ↦ sum_fin_succ_sub_castSucc_eq_zero (fun f ↦ dzY (i, f) ⬝ᵥ vNext (i, f))
      (hy0 i) (hyLast i)]
  rw [hxSum, hySum, add_zero, add_zero, ← Finset.sum_div, div_eq_zero_iff] at hsum0
  have hsub := hsum0.resolve_right hdt
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsub; exact hsub

/-- **Discrete global volume conservation**: in a closed rectangular basin (`IsImpermeableXBoundary`
and `IsImpermeableYBoundary`) with `dt ≠ 0`, `IsDiscreteDepthContinuity` implies
`∑ p, etaNext p = ∑ p, etaCurr p`. -/
theorem sum_etaNext_eq_sum_etaCurr_of_isDiscreteDepthContinuity {dt dx dy : ℝ} (hdt : dt ≠ 0)
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    (hCont : IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext)
    (huB : IsImpermeableXBoundary uNext) (hvB : IsImpermeableYBoundary vNext) :
    (∑ p : Fin ni × Fin nj, etaNext p) = ∑ p : Fin ni × Fin nj, etaCurr p :=
  sum_etaNext_eq_sum_etaCurr_of_zero_boundary_flux hdt hCont
    (fun j ↦ by rw [huB (0, j) (Or.inl rfl), dotProduct_zero])
    (fun j ↦ by rw [huB (Fin.last ni, j) (Or.inr (Fin.val_last ni)), dotProduct_zero])
    (fun i ↦ by rw [hvB (i, 0) (Or.inl rfl), dotProduct_zero])
    (fun i ↦ by rw [hvB (i, Fin.last nj) (Or.inr (Fin.val_last nj)), dotProduct_zero])

end StaggeredContinuity

/-! ### 2. Coupled Five-Diagonal Free-Surface Linear Equation and Substitution Equivalence -/

section FiveDiagCoupling

variable {ni nj nk : ℕ}

/-- Symmetric five-point finite-difference matrix on `Fin ni × Fin nj` with interior $x$-face
conductances `pX` and interior $y$-face conductances `qY` (impermeable outer basin walls). -/
def fiveDiagStencilMatrix (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) : Matrix (Fin ni × Fin nj) (Fin ni × Fin nj) ℝ :=
  Matrix.of fun p p' ↦
    if p' = p then 1 + (if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0) +
      (if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0) +
      (if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0) +
      (if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0)
    else if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then -pX (p.1.castSucc, p.2)
    else if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then -pX (p.1.succ, p.2)
    else if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then -qY (p.1, p.2.castSucc)
    else if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then -qY (p.1, p.2.succ) else 0
theorem fiveDiagStencilMatrix_def (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) : fiveDiagStencilMatrix pX qY = Matrix.of fun p p' ↦
      if p' = p then 1 + (if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0) +
        (if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0) +
        (if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0) +
        (if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0)
      else if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then -pX (p.1.castSucc, p.2)
      else if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then -pX (p.1.succ, p.2)
      else if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then -qY (p.1, p.2.castSucc)
      else if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then -qY (p.1, p.2.succ) else 0 := by rfl
@[simp, grind =] theorem fiveDiagStencilMatrix_apply (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (p p' : Fin ni × Fin nj) :
    fiveDiagStencilMatrix pX qY p p' =
      if p' = p then 1 + (if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0) +
        (if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0) +
        (if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0) +
        (if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0)
      else if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then -pX (p.1.castSucc, p.2)
      else if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then -pX (p.1.succ, p.2)
      else if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then -qY (p.1, p.2.castSucc)
      else if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then -qY (p.1, p.2.succ) else 0 := by rfl
@[grind =] theorem fiveDiagStencilMatrix_diag (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (p : Fin ni × Fin nj) :
    fiveDiagStencilMatrix pX qY p p = 1 + (if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0) +
      (if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0) +
      (if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0) +
      (if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0) := by simp

private lemma fiveDiagStencilMatrix_entry_decomp (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (p p' : Fin ni × Fin nj) :
    fiveDiagStencilMatrix pX qY p p' =
      (if p' = p then fiveDiagStencilMatrix pX qY p p else 0) +
      (if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then -pX (p.1.castSucc, p.2) else 0) +
      (if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then -pX (p.1.succ, p.2) else 0) +
      (if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then -qY (p.1, p.2.castSucc) else 0) +
      (if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then -qY (p.1, p.2.succ) else 0) := by
  rcases eq_or_ne p' p with rfl | hne
  · simp
  · rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rcases p' with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    conv_lhs => rw [fiveDiagStencilMatrix_apply]
    simp only [hne, ↓reduceIte, zero_add, Fin.mk.injEq]; split_ifs <;> first | omega | ring

private lemma sum_west_neighbor_ite (F : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    (∑ p' : Fin ni × Fin nj, if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then F p' else 0) =
      if h : 0 < p.1.1 then
        F (⟨p.1.1 - 1, (Nat.sub_lt h zero_lt_one).trans p.1.2⟩, p.2) else 0 := by
  split_ifs with h
  · let q : Fin ni × Fin nj := (⟨p.1.1 - 1, (Nat.sub_lt h zero_lt_one).trans p.1.2⟩, p.2)
    have hiff : ∀ p', (p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1) ↔ p' = q := fun p' ↦
      ⟨fun hp ↦ Prod.ext (Fin.ext (by dsimp [q]; omega)) hp.1,
        fun hp ↦ by subst hp; exact ⟨rfl, by dsimp [q]; omega⟩⟩
    simp_rw [hiff]; simp [q]
  · exact Finset.sum_eq_zero fun p' _ ↦ by simp [show ¬(p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1) by omega]

private lemma sum_east_neighbor_ite (F : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    (∑ p' : Fin ni × Fin nj, if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then F p' else 0) =
      if h : p.1.1 + 1 < ni then F (⟨p.1.1 + 1, h⟩, p.2) else 0 := by
  split_ifs with h
  · let q : Fin ni × Fin nj := (⟨p.1.1 + 1, h⟩, p.2)
    have hiff : ∀ p', (p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1) ↔ p' = q := fun p' ↦
      ⟨fun hp ↦ Prod.ext (Fin.ext (by dsimp [q]; omega)) hp.1, fun hp ↦ hp ▸ ⟨rfl, rfl⟩⟩
    simp_rw [hiff]; simp [q]
  · exact Finset.sum_eq_zero fun p' _ ↦ by
      simp [show ¬(p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1) from fun hp ↦ h (hp.2 ▸ p'.1.2)]

private lemma sum_south_neighbor_ite (F : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    (∑ p' : Fin ni × Fin nj, if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then F p' else 0) =
      if h : 0 < p.2.1 then
        F (p.1, ⟨p.2.1 - 1, (Nat.sub_lt h zero_lt_one).trans p.2.2⟩) else 0 := by
  split_ifs with h
  · let q : Fin ni × Fin nj := (p.1, ⟨p.2.1 - 1, (Nat.sub_lt h zero_lt_one).trans p.2.2⟩)
    have hiff : ∀ p', (p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1) ↔ p' = q := fun p' ↦
      ⟨fun hp ↦ Prod.ext hp.1 (Fin.ext (by dsimp [q]; omega)),
        fun hp ↦ by subst hp; exact ⟨rfl, by dsimp [q]; omega⟩⟩
    simp_rw [hiff]; simp [q]
  · exact Finset.sum_eq_zero fun p' _ ↦ by simp [show ¬(p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1) by omega]

private lemma sum_north_neighbor_ite (F : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    (∑ p' : Fin ni × Fin nj, if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then F p' else 0) =
      if h : p.2.1 + 1 < nj then F (p.1, ⟨p.2.1 + 1, h⟩) else 0 := by
  split_ifs with h
  · let q : Fin ni × Fin nj := (p.1, ⟨p.2.1 + 1, h⟩)
    have hiff : ∀ p', (p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1) ↔ p' = q := fun p' ↦
      ⟨fun hp ↦ Prod.ext hp.1 (Fin.ext (by dsimp [q]; omega)), fun hp ↦ hp ▸ ⟨rfl, rfl⟩⟩
    simp_rw [hiff]; simp [q]
  · exact Finset.sum_eq_zero fun p' _ ↦ by
      simp [show ¬(p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1) from fun hp ↦ h (hp.2 ▸ p'.2.2)]

/-- Row-wise action of `fiveDiagStencilMatrix pX qY` on a cell-centered field `zeta`. -/
@[simp, grind =] theorem mulVec_fiveDiagStencilMatrix_apply (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (zeta : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    (fiveDiagStencilMatrix pX qY *ᵥ zeta) p = zeta p +
      (if hL : 0 < p.1.1 then pX (p.1.castSucc, p.2) *
        (zeta p - zeta (⟨p.1.1 - 1, (Nat.sub_lt hL zero_lt_one).trans p.1.2⟩, p.2)) else 0) -
      (if hR : p.1.1 + 1 < ni then
        pX (p.1.succ, p.2) * (zeta (⟨p.1.1 + 1, hR⟩, p.2) - zeta p) else 0) +
      (if hB : 0 < p.2.1 then qY (p.1, p.2.castSucc) *
        (zeta p - zeta (p.1, ⟨p.2.1 - 1, (Nat.sub_lt hB zero_lt_one).trans p.2.2⟩)) else 0) -
      (if hT : p.2.1 + 1 < nj then
        qY (p.1, p.2.succ) * (zeta (p.1, ⟨p.2.1 + 1, hT⟩) - zeta p) else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ p' : Fin ni × Fin nj, fiveDiagStencilMatrix pX qY p p' * zeta p' =
      (if p' = p then fiveDiagStencilMatrix pX qY p p * zeta p' else 0) +
      (if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then -pX (p.1.castSucc, p.2) * zeta p' else 0) +
      (if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then -pX (p.1.succ, p.2) * zeta p' else 0) +
      (if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then -qY (p.1, p.2.castSucc) * zeta p' else 0) +
      (if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then -qY (p.1, p.2.succ) * zeta p' else 0) := fun p' ↦ by
    rw [fiveDiagStencilMatrix_entry_decomp pX qY p p']; simp only [add_mul, ite_mul, zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib, sum_west_neighbor_ite, sum_east_neighbor_ite,
    sum_south_neighbor_ite, sum_north_neighbor_ite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fiveDiagStencilMatrix_diag]
  split_ifs <;> ring

/-- Physical water-column explicit backward-sweep vector `Ω^{(1)}`. -/
noncomputable def physColOmega1 (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB : ℝ) : Fin nk → ℝ :=
  let a := colSubDiag dt dz dzFace nuFace; let c := colSuperDiag dt dz dzFace nuFace
  colOmega1 a (colDiag a c) c (colExplicitRhs dt dz uCurr explicitTerm tauW tauB)
theorem physColOmega1_def (dt : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB : ℝ) :
    physColOmega1 dt dz dzFace nuFace uCurr explicitTerm tauW tauB =
      let a := colSubDiag dt dz dzFace nuFace; let c := colSuperDiag dt dz dzFace nuFace
      colOmega1 a (colDiag a c) c (colExplicitRhs dt dz uCurr explicitTerm tauW tauB) := by rfl

/-- Physical water-column elevation-gradient backward-sweep vector `Ω^{(2)}`. -/
noncomputable def physColOmega2 (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) : Fin nk → ℝ :=
  let a := colSubDiag dt dz dzFace nuFace; let c := colSuperDiag dt dz dzFace nuFace
  colOmega2 g dt dh a (colDiag a c) c
theorem physColOmega2_def (g dt dh : ℝ) (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ) :
    physColOmega2 g dt dh dz dzFace nuFace =
      let a := colSubDiag dt dz dzFace nuFace; let c := colSuperDiag dt dz dzFace nuFace
      colOmega2 g dt dh a (colDiag a c) c := by rfl

/-- Barotropic face conductance `-(dt / dh) * (dz ⬝ᵥ physColOmega2 g dt dh dz dzFace nuFace)`. -/
noncomputable def physFaceConductance (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) : ℝ :=
  -(dt / dh) * (dz ⬝ᵥ physColOmega2 g dt dh dz dzFace nuFace)
theorem physFaceConductance_def (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) : physFaceConductance g dt dh dz dzFace nuFace =
      -(dt / dh) * (dz ⬝ᵥ physColOmega2 g dt dh dz dzFace nuFace) := by rfl

/-- **Strict positivity of physical face conductance** on any nonempty column (`0 < nk`). -/
theorem physFaceConductance_pos (hnk : 0 < nk) {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (hdz : ∀ k, 0 < dz k) (hdzF : ∀ l, 0 < dzFace l) (hnu : ∀ l, 0 ≤ nuFace l) :
    0 < physFaceConductance g dt dh dz dzFace nuFace :=
  neg_div_mul_dotProduct_dz_colOmega2_pos hnk hg hdt hdh hdz hdzF hnu

/-- Coupled five-diagonal matrix built from face thicknesses `dzX`, `dzY` and `omega2X`, `omega2Y`.
-/
noncomputable def fiveDiagOmegaMatrix (dt dx dy : ℝ)
    (dzX omega2X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega2Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    Matrix (Fin ni × Fin nj) (Fin ni × Fin nj) ℝ :=
  fiveDiagStencilMatrix (fun f ↦ -(dt / dx) * (dzX f ⬝ᵥ omega2X f))
    (fun f ↦ -(dt / dy) * (dzY f ⬝ᵥ omega2Y f))
theorem fiveDiagOmegaMatrix_def (dt dx dy : ℝ)
    (dzX omega2X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega2Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    fiveDiagOmegaMatrix dt dx dy dzX omega2X dzY omega2Y =
      fiveDiagStencilMatrix (fun f ↦ -(dt / dx) * (dzX f ⬝ᵥ omega2X f))
        (fun f ↦ -(dt / dy) * (dzY f ⬝ᵥ omega2Y f)) := by rfl

/-- Coupled free-surface right-hand side vector built from `etaCurr`, face layer-thickness vectors
`dzX`, `dzY`, and explicit column backward-sweep vectors `omega1X`, `omega1Y`. -/
noncomputable def fiveDiagOmegaRhs (dt dx dy : ℝ)
    (dzX omega1X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega1Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) : ℝ :=
  etaCurr p -
    (dt / dx) * ((if p.1.1 + 1 < ni then dzX (p.1.succ, p.2) ⬝ᵥ omega1X (p.1.succ, p.2) else 0) -
      (if 0 < p.1.1 then dzX (p.1.castSucc, p.2) ⬝ᵥ omega1X (p.1.castSucc, p.2) else 0)) -
    (dt / dy) * ((if p.2.1 + 1 < nj then dzY (p.1, p.2.succ) ⬝ᵥ omega1Y (p.1, p.2.succ) else 0) -
      (if 0 < p.2.1 then dzY (p.1, p.2.castSucc) ⬝ᵥ omega1Y (p.1, p.2.castSucc) else 0))
theorem fiveDiagOmegaRhs_def (dt dx dy : ℝ)
    (dzX omega1X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega1Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    fiveDiagOmegaRhs dt dx dy dzX omega1X dzY omega1Y etaCurr p = etaCurr p -
      (dt / dx) * ((if p.1.1 + 1 < ni then dzX (p.1.succ, p.2) ⬝ᵥ omega1X (p.1.succ, p.2) else 0) -
        (if 0 < p.1.1 then dzX (p.1.castSucc, p.2) ⬝ᵥ omega1X (p.1.castSucc, p.2) else 0)) -
      (dt / dy) * ((if p.2.1 + 1 < nj then dzY (p.1, p.2.succ) ⬝ᵥ omega1Y (p.1, p.2.succ) else 0) -
        (if 0 < p.2.1 then dzY (p.1, p.2.castSucc) ⬝ᵥ omega1Y (p.1, p.2.castSucc) else 0)) := by rfl
@[simp, grind =] theorem fiveDiagOmegaRhs_apply (dt dx dy : ℝ)
    (dzX omega1X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega1Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr : Fin ni × Fin nj → ℝ) (p : Fin ni × Fin nj) :
    fiveDiagOmegaRhs dt dx dy dzX omega1X dzY omega1Y etaCurr p = etaCurr p -
      (dt / dx) * ((if p.1.1 + 1 < ni then dzX (p.1.succ, p.2) ⬝ᵥ omega1X (p.1.succ, p.2) else 0) -
        (if 0 < p.1.1 then dzX (p.1.castSucc, p.2) ⬝ᵥ omega1X (p.1.castSucc, p.2) else 0)) -
      (dt / dy) * ((if p.2.1 + 1 < nj then dzY (p.1, p.2.succ) ⬝ᵥ omega1Y (p.1, p.2.succ) else 0) -
        (if 0 < p.2.1 then dzY (p.1, p.2.castSucc) ⬝ᵥ omega1Y (p.1, p.2.castSucc) else 0)) := by rfl

section PhysCouplingDefs

variable (g dt dx dy : ℝ)
  (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
  (dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ)
  (uCurr explicitX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
  (tauWX tauBX : Fin (ni + 1) × Fin nj → ℝ)
  (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
  (dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ)
  (vCurr explicitY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
  (tauWY tauBY : Fin ni × Fin (nj + 1) → ℝ)

/-- Physical coupled five-diagonal free-surface matrix `fiveDiagMatrix`. -/
noncomputable def fiveDiagMatrix : Matrix (Fin ni × Fin nj) (Fin ni × Fin nj) ℝ :=
  fiveDiagOmegaMatrix dt dx dy
    dzX (fun f ↦ physColOmega2 g dt dx (dzX f) (dzFaceX f) (nuFaceX f))
    dzY (fun f ↦ physColOmega2 g dt dy (dzY f) (dzFaceY f) (nuFaceY f))
theorem fiveDiagMatrix_def :
    fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY =
      fiveDiagStencilMatrix
        (fun f ↦ physFaceConductance g dt dx (dzX f) (dzFaceX f) (nuFaceX f))
        (fun f ↦ physFaceConductance g dt dy (dzY f) (dzFaceY f) (nuFaceY f)) := by rfl

/-- Physical coupled five-diagonal right-hand side `fiveDiagRhs`. -/
noncomputable def fiveDiagRhs (etaCurr : Fin ni × Fin nj → ℝ) : Fin ni × Fin nj → ℝ :=
  fiveDiagOmegaRhs dt dx dy
    dzX (fun f ↦ physColOmega1 dt (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
      (tauWX f) (tauBX f))
    dzY (fun f ↦ physColOmega1 dt (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
      (tauWY f) (tauBY f)) etaCurr
theorem fiveDiagRhs_def (etaCurr : Fin ni × Fin nj → ℝ) :
    fiveDiagRhs dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
        dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr =
      fiveDiagOmegaRhs dt dx dy
        dzX (fun f ↦ physColOmega1 dt (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
          (tauWX f) (tauBX f))
        dzY (fun f ↦ physColOmega1 dt (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
          (tauWY f) (tauBY f)) etaCurr := by rfl

end PhysCouplingDefs

/-- **Exact substitution equivalence (general `Ω` form)**: when `dt ≠ 0`, outer basin walls are
impermeable, and every interior face velocity satisfies `uNext f = omega1X f + Δζ_x • omega2X f`
and `vNext f = omega1Y f + Δζ_y • omega2Y f`, `IsDiscreteDepthContinuity` holds iff
`fiveDiagOmegaMatrix ... *ᵥ etaNext = fiveDiagOmegaRhs ... etaCurr`. -/
theorem isDiscreteDepthContinuity_iff_fiveDiagOmegaMatrix_mulVec {dt dx dy : ℝ} (hdt : dt ≠ 0)
    (dzX omega1X omega2X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega1Y omega2Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    (huInt : ∀ f : Fin (ni + 1) × Fin nj, (hf : IsInteriorXFace f) →
      uNext f = omega1X f + (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) • omega2X f)
    (huBnd : IsImpermeableXBoundary uNext)
    (hvInt : ∀ f : Fin ni × Fin (nj + 1), (hf : IsInteriorYFace f) →
      vNext f = omega1Y f + (etaNext (topYCell f hf) - etaNext (botYCell f hf)) • omega2Y f)
    (hvBnd : IsImpermeableYBoundary vNext) :
    IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext ↔
      fiveDiagOmegaMatrix dt dx dy dzX omega2X dzY omega2Y *ᵥ etaNext =
        fiveDiagOmegaRhs dt dx dy dzX omega1X dzY omega1Y etaCurr := by
  rw [isDiscreteDepthContinuity_def, funext_iff]; refine forall_congr' fun p ↦ ?_
  have hxR : dzX (p.1.succ, p.2) ⬝ᵥ uNext (p.1.succ, p.2) = if hR : p.1.1 + 1 < ni then
      dzX (p.1.succ, p.2) ⬝ᵥ omega1X (p.1.succ, p.2) +
        (dzX (p.1.succ, p.2) ⬝ᵥ omega2X (p.1.succ, p.2)) *
          (etaNext (⟨p.1.1 + 1, hR⟩, p.2) - etaNext p) else 0 := by
    split_ifs with hR
    · have hf : IsInteriorXFace (p.1.succ, p.2) := ⟨Nat.succ_pos p.1.1, hR⟩
      have hlc : leftXCell (p.1.succ, p.2) hf = p := Prod.ext (Fin.ext (Nat.succ_sub_one p.1.1)) rfl
      rw [huInt _ hf, show rightXCell (p.1.succ, p.2) hf = (⟨p.1.1 + 1, hR⟩, p.2) from rfl, hlc,
        dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]
    · rw [huBnd _ (Or.inr (by have := p.1.2; dsimp; omega)), dotProduct_zero]
  have hxL : dzX (p.1.castSucc, p.2) ⬝ᵥ uNext (p.1.castSucc, p.2) = if hL : 0 < p.1.1 then
      dzX (p.1.castSucc, p.2) ⬝ᵥ omega1X (p.1.castSucc, p.2) +
        (dzX (p.1.castSucc, p.2) ⬝ᵥ omega2X (p.1.castSucc, p.2)) *
          (etaNext p - etaNext (⟨p.1.1 - 1, (Nat.sub_lt hL zero_lt_one).trans p.1.2⟩, p.2))
      else 0 := by
    split_ifs with hL
    · rw [huInt _ ⟨hL, p.1.2⟩, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]; rfl
    · rw [huBnd _ (Or.inl (by dsimp; omega)), dotProduct_zero]
  have hyT : dzY (p.1, p.2.succ) ⬝ᵥ vNext (p.1, p.2.succ) = if hT : p.2.1 + 1 < nj then
      dzY (p.1, p.2.succ) ⬝ᵥ omega1Y (p.1, p.2.succ) +
        (dzY (p.1, p.2.succ) ⬝ᵥ omega2Y (p.1, p.2.succ)) *
          (etaNext (p.1, ⟨p.2.1 + 1, hT⟩) - etaNext p) else 0 := by
    split_ifs with hT
    · have hf : IsInteriorYFace (p.1, p.2.succ) := ⟨Nat.succ_pos p.2.1, hT⟩
      have hbc : botYCell (p.1, p.2.succ) hf = p := Prod.ext rfl (Fin.ext (Nat.succ_sub_one p.2.1))
      rw [hvInt _ hf, show topYCell (p.1, p.2.succ) hf = (p.1, ⟨p.2.1 + 1, hT⟩) from rfl, hbc,
        dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]
    · rw [hvBnd _ (Or.inr (by have := p.2.2; dsimp; omega)), dotProduct_zero]
  have hyB : dzY (p.1, p.2.castSucc) ⬝ᵥ vNext (p.1, p.2.castSucc) = if hB : 0 < p.2.1 then
      dzY (p.1, p.2.castSucc) ⬝ᵥ omega1Y (p.1, p.2.castSucc) +
        (dzY (p.1, p.2.castSucc) ⬝ᵥ omega2Y (p.1, p.2.castSucc)) *
          (etaNext p - etaNext (p.1, ⟨p.2.1 - 1, (Nat.sub_lt hB zero_lt_one).trans p.2.2⟩))
      else 0 := by
    split_ifs with hB
    · rw [hvInt _ ⟨hB, p.2.2⟩, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]; rfl
    · rw [hvBnd _ (Or.inl (by dsimp; omega)), dotProduct_zero]
  rw [cellDepthContinuityEq_def, hxR, hxL, hyT, hyB, fiveDiagOmegaMatrix_def,
    mulVec_fiveDiagStencilMatrix_apply, fiveDiagOmegaRhs_apply]
  rw [show ∀ x : ℝ, x = 0 ↔ dt * x = 0 from fun x ↦
    ⟨fun hx ↦ by rw [hx, mul_zero], fun hx ↦ (mul_eq_zero.mp hx).resolve_left hdt⟩]
  have hdt_cancel := mul_div_cancel₀ (etaNext p - etaCurr p) hdt
  split_ifs <;> exact ⟨fun h ↦ by linear_combination h - hdt_cancel,
    fun h ↦ by linear_combination h + hdt_cancel⟩

/-- **Exact substitution equivalence (physical column `colOmega1` / `colOmega2` form)**. -/
theorem isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec {g dt dx dy : ℝ} (hdt : dt ≠ 0)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ)
    (uCurr explicitX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (tauWX tauBX : Fin (ni + 1) × Fin nj → ℝ)
    (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ)
    (vCurr explicitY : Fin ni × Fin (nj + 1) → Fin nk → ℝ) (tauWY tauBY : Fin ni × Fin (nj + 1) → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    (huInt : ∀ f (hf : IsInteriorXFace f), uNext f =
      physColOmega1 dt (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f) (tauWX f) (tauBX f) +
        (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) •
          physColOmega2 g dt dx (dzX f) (dzFaceX f) (nuFaceX f))
    (huBnd : IsImpermeableXBoundary uNext)
    (hvInt : ∀ f (hf : IsInteriorYFace f), vNext f =
      physColOmega1 dt (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f) (tauWY f) (tauBY f) +
        (etaNext (topYCell f hf) - etaNext (botYCell f hf)) •
          physColOmega2 g dt dy (dzY f) (dzFaceY f) (nuFaceY f))
    (hvBnd : IsImpermeableYBoundary vNext) :
    IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext ↔
      fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY *ᵥ etaNext =
        fiveDiagRhs dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
          dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr := by
  rw [fiveDiagMatrix, fiveDiagRhs]
  exact isDiscreteDepthContinuity_iff_fiveDiagOmegaMatrix_mulVec hdt dzX _ _ dzY _ _
    etaCurr etaNext huInt huBnd hvInt hvBnd

/-- **Term-for-term interior-cell expansion**: at any strictly interior cell `p = (i, j)`, row `p`
of `fiveDiagOmegaMatrix ... *ᵥ etaNext = fiveDiagOmegaRhs ... etaCurr` matches the five-point
elevation stencil term-for-term. -/
theorem fiveDiagMatrix_mulVec_eq_rhs_interior_iff (dt dx dy : ℝ)
    (dzX omega1X omega2X : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzY omega1Y omega2Y : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ) {p : Fin ni × Fin nj}
    (hL : 0 < p.1.1) (hR : p.1.1 + 1 < ni) (hB : 0 < p.2.1) (hT : p.2.1 + 1 < nj) :
    (fiveDiagOmegaMatrix dt dx dy dzX omega2X dzY omega2Y *ᵥ etaNext) p =
        fiveDiagOmegaRhs dt dx dy dzX omega1X dzY omega1Y etaCurr p ↔
      etaNext p + (dt / dx) *
          ((dzX (p.1.succ, p.2) ⬝ᵥ omega2X (p.1.succ, p.2)) *
              (etaNext (⟨p.1.1 + 1, hR⟩, p.2) - etaNext p) -
            (dzX (p.1.castSucc, p.2) ⬝ᵥ omega2X (p.1.castSucc, p.2)) *
              (etaNext p - etaNext (⟨p.1.1 - 1, (Nat.sub_lt hL zero_lt_one).trans p.1.2⟩, p.2))) +
        (dt / dy) *
          ((dzY (p.1, p.2.succ) ⬝ᵥ omega2Y (p.1, p.2.succ)) *
              (etaNext (p.1, ⟨p.2.1 + 1, hT⟩) - etaNext p) -
            (dzY (p.1, p.2.castSucc) ⬝ᵥ omega2Y (p.1, p.2.castSucc)) *
              (etaNext p - etaNext (p.1, ⟨p.2.1 - 1, (Nat.sub_lt hB zero_lt_one).trans p.2.2⟩))) =
      etaCurr p -
        (dt / dx) * (dzX (p.1.succ, p.2) ⬝ᵥ omega1X (p.1.succ, p.2) -
          dzX (p.1.castSucc, p.2) ⬝ᵥ omega1X (p.1.castSucc, p.2)) -
        (dt / dy) * (dzY (p.1, p.2.succ) ⬝ᵥ omega1Y (p.1, p.2.succ) -
          dzY (p.1, p.2.castSucc) ⬝ᵥ omega1Y (p.1, p.2.castSucc)) := by
  rw [fiveDiagOmegaMatrix_def, mulVec_fiveDiagStencilMatrix_apply, fiveDiagOmegaRhs_apply]
  simp only [hL, hR, hB, hT, ↓reduceDIte, ↓reduceIte]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

end FiveDiagCoupling

/-! ### 3. Sparsity, Symmetry, Strict Diagonal Dominance, SPD, and Conjugate Gradient -/

section FiveDiagProperties

variable {ni nj nk : ℕ}

/-- **Five-diagonal stencil sparsity (conductance form)**: `fiveDiagStencilMatrix pX qY p p' = 0`
whenever the grid Manhattan distance between `p` and `p'` exceeds `1`. -/
theorem fiveDiagStencilMatrix_apply_eq_zero_of_l1Dist_gt_one
    (pX : Fin (ni + 1) × Fin nj → ℝ) (qY : Fin ni × Fin (nj + 1) → ℝ) {p p' : Fin ni × Fin nj}
    (hdist : 1 < Int.natAbs ((p.1.1 : ℤ) - p'.1.1) + Int.natAbs ((p.2.1 : ℤ) - p'.2.1)) :
    fiveDiagStencilMatrix pX qY p p' = 0 := by
  rw [fiveDiagStencilMatrix_apply]
  have hne : p' ≠ p := by rintro rfl; simp at hdist
  have h1 : ¬ (p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1) := fun ⟨h, _⟩ ↦ by have := congrArg Fin.val h; omega
  have h2 : ¬ (p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1) := fun ⟨h, _⟩ ↦ by have := congrArg Fin.val h; omega
  have h3 : ¬ (p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1) := fun ⟨h, _⟩ ↦ by have := congrArg Fin.val h; omega
  have h4 : ¬ (p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1) := fun ⟨h, _⟩ ↦ by have := congrArg Fin.val h; omega
  simp only [hne, h1, h2, h3, h4, ↓reduceIte]

/-- **Symmetry of `fiveDiagStencilMatrix`**: `(fiveDiagStencilMatrix pX qY).IsSymm`. -/
theorem isSymm_fiveDiagStencilMatrix (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) : (fiveDiagStencilMatrix pX qY).IsSymm := by
  ext p p'; rw [Matrix.transpose_apply]
  rcases eq_or_ne p p' with rfl | hne
  · rfl
  · have hne' : p' ≠ p := hne.symm
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rcases p' with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    rw [fiveDiagStencilMatrix_apply, fiveDiagStencilMatrix_apply]
    simp only [hne, hne', ↓reduceIte, Fin.mk.injEq]
    split_ifs with h1 _ h2' _ _ h2 h1'' _ _ _ h3 _ _ _ h4''' h4 _ _ h3''''
    all_goals try omega
    · rcases h1 with ⟨rfl, h1i⟩; congr 2; exact Prod.ext (Fin.ext h1i.symm) rfl
    · rcases h2 with ⟨rfl, h2i⟩; congr 2; exact Prod.ext (Fin.ext h2i) rfl
    · rcases h3 with ⟨rfl, h3j⟩; congr 2; exact Prod.ext rfl (Fin.ext h3j.symm)
    · rcases h4 with ⟨rfl, h4j⟩; congr 2; exact Prod.ext rfl (Fin.ext h4j)
    · rfl

/-- Hermitian symmetry of `fiveDiagStencilMatrix pX qY` over `ℝ`. -/
theorem isHermitian_fiveDiagStencilMatrix (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) : (fiveDiagStencilMatrix pX qY).IsHermitian := by
  ext p p'; simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congr_fun (congr_fun (isSymm_fiveDiagStencilMatrix pX qY) p) p'

section SymmFiveDiagMatrix
variable (g dt dx dy : ℝ) (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
  (dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ)
  (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
  (dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ)

/-- **Five-diagonal stencil sparsity**: `fiveDiagMatrix ... p p' = 0` when Manhattan distance `> 1`.
-/
theorem fiveDiagMatrix_apply_eq_zero_of_l1Dist_gt_one {p p' : Fin ni × Fin nj}
    (hdist : 1 < Int.natAbs ((p.1.1 : ℤ) - p'.1.1) + Int.natAbs ((p.2.1 : ℤ) - p'.2.1)) :
    fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY p p' = 0 := by
  rw [fiveDiagMatrix_def]; exact fiveDiagStencilMatrix_apply_eq_zero_of_l1Dist_gt_one _ _ hdist

/-- **Symmetry of `fiveDiagMatrix`**. -/
theorem isSymm_fiveDiagMatrix :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).IsSymm := by
  rw [fiveDiagMatrix_def]; exact isSymm_fiveDiagStencilMatrix _ _

/-- **Hermitian symmetry of `fiveDiagMatrix`**. -/
theorem isHermitian_fiveDiagMatrix :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).IsHermitian := by
  rw [fiveDiagMatrix_def]; exact isHermitian_fiveDiagStencilMatrix _ _
end SymmFiveDiagMatrix

/-- Exact off-diagonal `ℓ₁` row sum of `fiveDiagStencilMatrix pX qY` at cell `p`. -/
@[simp, grind =] theorem offDiagRowSum_fiveDiagStencilMatrix (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (p : Fin ni × Fin nj) :
    (fiveDiagStencilMatrix pX qY).offDiagRowSum p =
      (if 0 < p.1.1 then ‖pX (p.1.castSucc, p.2)‖ else 0) +
      (if p.1.1 + 1 < ni then ‖pX (p.1.succ, p.2)‖ else 0) +
      (if 0 < p.2.1 then ‖qY (p.1, p.2.castSucc)‖ else 0) +
      (if p.2.1 + 1 < nj then ‖qY (p.1, p.2.succ)‖ else 0) := by
  have hnorm : ∀ p' : Fin ni × Fin nj, ‖fiveDiagStencilMatrix pX qY p p'‖ =
      (if p' = p then ‖fiveDiagStencilMatrix pX qY p p‖ else 0) +
      (if p'.2 = p.2 ∧ p'.1.1 + 1 = p.1.1 then ‖pX (p.1.castSucc, p.2)‖ else 0) +
      (if p'.2 = p.2 ∧ p.1.1 + 1 = p'.1.1 then ‖pX (p.1.succ, p.2)‖ else 0) +
      (if p'.1 = p.1 ∧ p'.2.1 + 1 = p.2.1 then ‖qY (p.1, p.2.castSucc)‖ else 0) +
      (if p'.1 = p.1 ∧ p.2.1 + 1 = p'.2.1 then ‖qY (p.1, p.2.succ)‖ else 0) := fun p' ↦ by
    conv_lhs => rw [fiveDiagStencilMatrix_entry_decomp pX qY p p']
    rcases eq_or_ne p' p with rfl | hne
    · simp
    · rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rcases p' with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
      simp only [hne, ↓reduceIte, zero_add, Fin.mk.injEq]
      split_ifs <;> first | omega | simp only [norm_neg, norm_zero, add_zero, zero_add]
  have hfull : (∑ p' : Fin ni × Fin nj, ‖fiveDiagStencilMatrix pX qY p p'‖) =
      ‖fiveDiagStencilMatrix pX qY p p‖ + (if 0 < p.1.1 then ‖pX (p.1.castSucc, p.2)‖ else 0) +
      (if p.1.1 + 1 < ni then ‖pX (p.1.succ, p.2)‖ else 0) +
      (if 0 < p.2.1 then ‖qY (p.1, p.2.castSucc)‖ else 0) +
      (if p.2.1 + 1 < nj then ‖qY (p.1, p.2.succ)‖ else 0) := by
    rw [Finset.sum_congr rfl fun p' _ ↦ hnorm p']; simp only [Finset.sum_add_distrib]
    rw [sum_west_neighbor_ite (fun _ ↦ ‖pX (p.1.castSucc, p.2)‖) p,
      sum_east_neighbor_ite (fun _ ↦ ‖pX (p.1.succ, p.2)‖) p,
      sum_south_neighbor_ite (fun _ ↦ ‖qY (p.1, p.2.castSucc)‖) p,
      sum_north_neighbor_ite (fun _ ↦ ‖qY (p.1, p.2.succ)‖) p]; simp
  have herase := Finset.add_sum_erase Finset.univ
    (fun p' ↦ ‖fiveDiagStencilMatrix pX qY p p'‖) (Finset.mem_univ p)
  rw [← Matrix.offDiagRowSum_def, hfull] at herase; linarith

private lemma fiveDiagStencilMatrix_diag_nonneg
    {pX : Fin (ni + 1) × Fin nj → ℝ} {qY : Fin ni × Fin (nj + 1) → ℝ}
    (hpX : ∀ f, IsInteriorXFace f → 0 ≤ pX f) (hqY : ∀ f, IsInteriorYFace f → 0 ≤ qY f)
    (p : Fin ni × Fin nj) : 0 ≤ fiveDiagStencilMatrix pX qY p p := by
  have hL : 0 ≤ (if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0) := by
    split_ifs with h; exacts [hpX _ ⟨h, p.1.2⟩, le_rfl]
  have hR : 0 ≤ (if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0) := by
    split_ifs with h; exacts [hpX _ ⟨Nat.succ_pos p.1.1, h⟩, le_rfl]
  have hB : 0 ≤ (if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0) := by
    split_ifs with h; exacts [hqY _ ⟨h, p.2.2⟩, le_rfl]
  have hT : 0 ≤ (if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0) := by
    split_ifs with h; exacts [hqY _ ⟨Nat.succ_pos p.2.1, h⟩, le_rfl]
  rw [fiveDiagStencilMatrix_diag]; linarith

/-- Whenever all interior horizontal face conductances are nonnegative, every row dominance margin
of `fiveDiagStencilMatrix pX qY` equals `1` identically. -/
theorem rowDomMargin_fiveDiagStencilMatrix_eq_one
    {pX : Fin (ni + 1) × Fin nj → ℝ} {qY : Fin ni × Fin (nj + 1) → ℝ}
    (hpX : ∀ f, IsInteriorXFace f → 0 ≤ pX f) (hqY : ∀ f, IsInteriorYFace f → 0 ≤ qY f)
    (p : Fin ni × Fin nj) : (fiveDiagStencilMatrix pX qY).rowDomMargin p = 1 := by
  rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg (fiveDiagStencilMatrix_diag_nonneg hpX hqY p),
    fiveDiagStencilMatrix_diag, offDiagRowSum_fiveDiagStencilMatrix]
  have hL : (if 0 < p.1.1 then ‖pX (p.1.castSucc, p.2)‖ else 0) =
      if 0 < p.1.1 then pX (p.1.castSucc, p.2) else 0 := by
    split_ifs with h; exacts [Real.norm_of_nonneg (hpX _ ⟨h, p.1.2⟩), rfl]
  have hR : (if p.1.1 + 1 < ni then ‖pX (p.1.succ, p.2)‖ else 0) =
      if p.1.1 + 1 < ni then pX (p.1.succ, p.2) else 0 := by
    split_ifs with h; exacts [Real.norm_of_nonneg (hpX _ ⟨Nat.succ_pos p.1.1, h⟩), rfl]
  have hB : (if 0 < p.2.1 then ‖qY (p.1, p.2.castSucc)‖ else 0) =
      if 0 < p.2.1 then qY (p.1, p.2.castSucc) else 0 := by
    split_ifs with h; exacts [Real.norm_of_nonneg (hqY _ ⟨h, p.2.2⟩), rfl]
  have hT : (if p.2.1 + 1 < nj then ‖qY (p.1, p.2.succ)‖ else 0) =
      if p.2.1 + 1 < nj then qY (p.1, p.2.succ) else 0 := by
    split_ifs with h; exacts [Real.norm_of_nonneg (hqY _ ⟨Nat.succ_pos p.2.1, h⟩), rfl]
  rw [hL, hR, hB, hT]; ring

/-- Strict row diagonal dominance of `fiveDiagStencilMatrix pX qY`. -/
theorem isStrictlyRowDiagDominant_fiveDiagStencilMatrix
    {pX : Fin (ni + 1) × Fin nj → ℝ} {qY : Fin ni × Fin (nj + 1) → ℝ}
    (hpX : ∀ f, IsInteriorXFace f → 0 ≤ pX f) (hqY : ∀ f, IsInteriorYFace f → 0 ≤ qY f) :
    (fiveDiagStencilMatrix pX qY).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_one fun p ↦
    (rowDomMargin_fiveDiagStencilMatrix_eq_one hpX hqY p).ge

/-- Strict column diagonal dominance of `fiveDiagStencilMatrix pX qY`. -/
theorem isStrictlyColDiagDominant_fiveDiagStencilMatrix
    {pX : Fin (ni + 1) × Fin nj → ℝ} {qY : Fin ni × Fin (nj + 1) → ℝ}
    (hpX : ∀ f, IsInteriorXFace f → 0 ≤ pX f) (hqY : ∀ f, IsInteriorYFace f → 0 ≤ qY f) :
    (fiveDiagStencilMatrix pX qY).IsStrictlyColDiagDominant :=
  (isHermitian_fiveDiagStencilMatrix pX qY).isStrictlyColDiagDominant_iff.mpr
    (isStrictlyRowDiagDominant_fiveDiagStencilMatrix hpX hqY)

private lemma sum_1d_dirichlet {n : ℕ} (cond : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    (∑ i : Fin n,
      (z i * (if hL : 0 < i.1 then
          cond i.castSucc * (z i - z ⟨i.1 - 1, (Nat.sub_lt hL zero_lt_one).trans i.2⟩) else 0) -
       z i * (if hR : i.1 + 1 < n then
          cond i.succ * (z ⟨i.1 + 1, hR⟩ - z i) else 0))) =
    ∑ f : Fin (n + 1), if hf : 0 < f.1 ∧ f.1 < n then
      cond f * (z ⟨f.1, hf.2⟩ - z ⟨f.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩) ^ 2
    else 0 := by
  let gL : Fin (n + 1) → ℝ := fun f ↦ if hf : 0 < f.1 ∧ f.1 < n then
    z ⟨f.1, hf.2⟩ * cond f * (z ⟨f.1, hf.2⟩ - z ⟨f.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩)
    else 0
  let gR : Fin (n + 1) → ℝ := fun f ↦ if hf : 0 < f.1 ∧ f.1 < n then
    -(z ⟨f.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩ * cond f *
      (z ⟨f.1, hf.2⟩ - z ⟨f.1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩)) else 0
  have hgL : (∑ f, gL f) = ∑ i : Fin n, z i * (if hL : 0 < i.1 then
      cond i.castSucc * (z i - z ⟨i.1 - 1, (Nat.sub_lt hL zero_lt_one).trans i.2⟩) else 0) := by
    rw [Fin.sum_univ_castSucc, show gL (Fin.last n) = 0 by simp [gL], add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [gL]; split_ifs with hf hL hL
    · rw [show (⟨(i.castSucc).1, hf.2⟩ : Fin n) = i from rfl,
        show (⟨(i.castSucc).1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩ : Fin n) =
          ⟨i.1 - 1, (Nat.sub_lt hL zero_lt_one).trans i.2⟩ from rfl]; ring
    · exact absurd hf.1 hL
    · exact absurd ⟨hL, i.2⟩ hf
    · ring
  have hgR : (∑ f, gR f) = ∑ i : Fin n,
      -(z i * (if hR : i.1 + 1 < n then cond i.succ * (z ⟨i.1 + 1, hR⟩ - z i) else 0)) := by
    rw [Fin.sum_univ_succ, show gR 0 = 0 by simp [gR], zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [gR]; split_ifs with hf hR hR
    · rw [show (⟨(i.succ).1 - 1, (Nat.sub_lt hf.1 zero_lt_one).trans hf.2⟩ : Fin n) = i from
        Fin.ext (Nat.succ_sub_one i.1),
        show (⟨(i.succ).1, hf.2⟩ : Fin n) = ⟨i.1 + 1, hR⟩ from rfl]; ring
    · exact absurd hf.2 hR
    · exact absurd ⟨Nat.succ_pos i.1, hR⟩ hf
    · ring
  calc (∑ i : Fin n, _) = (∑ f, gL f) + ∑ f, gR f := by
        rw [hgL, hgR, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ sub_eq_add_neg _ _
    _ = ∑ f, (gL f + gR f) := (Finset.sum_add_distrib).symm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by dsimp only [gL, gR]; split_ifs <;> ring

/-- **Discrete Dirichlet quadratic energy identity (stencil form)**. -/
theorem dotProduct_fiveDiagStencilMatrix_mulVec_eq (pX : Fin (ni + 1) × Fin nj → ℝ)
    (qY : Fin ni × Fin (nj + 1) → ℝ) (zeta : Fin ni × Fin nj → ℝ) :
    zeta ⬝ᵥ (fiveDiagStencilMatrix pX qY *ᵥ zeta) =
      (∑ p : Fin ni × Fin nj, zeta p ^ 2) +
      (∑ f : Fin (ni + 1) × Fin nj, if hf : IsInteriorXFace f then
        pX f * (zeta (rightXCell f hf) - zeta (leftXCell f hf)) ^ 2 else 0) +
      (∑ f : Fin ni × Fin (nj + 1), if hf : IsInteriorYFace f then
        qY f * (zeta (topYCell f hf) - zeta (botYCell f hf)) ^ 2 else 0) := by
  have hpoint : ∀ p : Fin ni × Fin nj, zeta p * (fiveDiagStencilMatrix pX qY *ᵥ zeta) p =
      zeta p ^ 2 +
      (zeta p * (if hL : 0 < p.1.1 then pX (p.1.castSucc, p.2) *
          (zeta p - zeta (⟨p.1.1 - 1, (Nat.sub_lt hL zero_lt_one).trans p.1.2⟩, p.2)) else 0) -
       zeta p * (if hR : p.1.1 + 1 < ni then
          pX (p.1.succ, p.2) * (zeta (⟨p.1.1 + 1, hR⟩, p.2) - zeta p) else 0)) +
      (zeta p * (if hB : 0 < p.2.1 then qY (p.1, p.2.castSucc) *
          (zeta p - zeta (p.1, ⟨p.2.1 - 1, (Nat.sub_lt hB zero_lt_one).trans p.2.2⟩)) else 0) -
       zeta p * (if hT : p.2.1 + 1 < nj then
          qY (p.1, p.2.succ) * (zeta (p.1, ⟨p.2.1 + 1, hT⟩) - zeta p) else 0)) := fun p ↦ by
    rw [mulVec_fiveDiagStencilMatrix_apply]; ring
  simp only [dotProduct, hpoint, Finset.sum_add_distrib]
  congr 1
  · congr 1; rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ ↦ sum_1d_dirichlet (fun f ↦ pX (f, j)) (fun i ↦ zeta (i, j))
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ sum_1d_dirichlet (fun f ↦ qY (i, f)) (fun j ↦ zeta (i, j))

/-- **Symmetric positive definiteness of `fiveDiagStencilMatrix`** for nonnegative conductances. -/
theorem posDef_fiveDiagStencilMatrix
    {pX : Fin (ni + 1) × Fin nj → ℝ} {qY : Fin ni × Fin (nj + 1) → ℝ}
    (hpX : ∀ f, IsInteriorXFace f → 0 ≤ pX f) (hqY : ∀ f, IsInteriorYFace f → 0 ≤ qY f) :
    (fiveDiagStencilMatrix pX qY).PosDef := by
  refine (isHermitian_fiveDiagStencilMatrix pX qY).posDef_of_isStrictlyRowDiagDominant
    (fun p ↦ ?_) (isStrictlyRowDiagDominant_fiveDiagStencilMatrix hpX hqY)
  rw [RCLike.re_to_real]; exact fiveDiagStencilMatrix_diag_nonneg hpX hqY p

private lemma physFaceConductance_nonneg_of_phys {g dt dh : ℝ} {dz : Fin nk → ℝ}
    {dzFace nuFace : Fin (nk + 1) → ℝ} (hg : 0 < g) (hdt : 0 < dt) (hdh : 0 < dh)
    (hdz : ∀ k, 0 < dz k) (hdzF : ∀ l, 0 < dzFace l) (hnu : ∀ l, 0 ≤ nuFace l) :
    0 ≤ physFaceConductance g dt dh dz dzFace nuFace := by
  rcases Nat.eq_zero_or_pos nk with rfl | hnk
  · simp [physFaceConductance_def]
  · exact (physFaceConductance_pos hnk hg hdt hdh hdz hdzF hnu).le

/-- **Discrete Dirichlet energy identity for `fiveDiagMatrix`**. -/
theorem dotProduct_fiveDiagMatrix_mulVec_eq (g dt dx dy : ℝ)
    (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ)
    (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
    (dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ) (zeta : Fin ni × Fin nj → ℝ) :
    zeta ⬝ᵥ (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY *ᵥ zeta) =
      (∑ p : Fin ni × Fin nj, zeta p ^ 2) +
      (∑ f : Fin (ni + 1) × Fin nj, if hf : IsInteriorXFace f then
        physFaceConductance g dt dx (dzX f) (dzFaceX f) (nuFaceX f) *
          (zeta (rightXCell f hf) - zeta (leftXCell f hf)) ^ 2 else 0) +
      (∑ f : Fin ni × Fin (nj + 1), if hf : IsInteriorYFace f then
        physFaceConductance g dt dy (dzY f) (dzFaceY f) (nuFaceY f) *
          (zeta (topYCell f hf) - zeta (botYCell f hf)) ^ 2 else 0) := by
  rw [fiveDiagMatrix_def]; exact dotProduct_fiveDiagStencilMatrix_mulVec_eq _ _ zeta

section PhysicalGridMatrix

variable {g dt dx dy : ℝ}
  {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ}
  {dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ}
  {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
  {dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ}
  (hg : 0 < g) (hdt : 0 < dt) (hdx : 0 < dx) (hdy : 0 < dy)
  (hdzX : ∀ f k, 0 < dzX f k) (hdzFX : ∀ f l, 0 < dzFaceX f l) (hnuX : ∀ f l, 0 ≤ nuFaceX f l)
  (hdzY : ∀ f k, 0 < dzY f k) (hdzFY : ∀ f l, 0 < dzFaceY f l) (hnuY : ∀ f l, 0 ≤ nuFaceY f l)

include hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY

/-- **Row diagonal-dominance margin of `fiveDiagMatrix`**: equals `1` at every cell `p`. -/
theorem rowDomMargin_fiveDiagMatrix_eq_one (p : Fin ni × Fin nj) :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).rowDomMargin p = 1 := by
  rw [fiveDiagMatrix_def]; exact rowDomMargin_fiveDiagStencilMatrix_eq_one
    (fun f _ ↦ physFaceConductance_nonneg_of_phys hg hdt hdx (hdzX f) (hdzFX f) (hnuX f))
    (fun f _ ↦ physFaceConductance_nonneg_of_phys hg hdt hdy (hdzY f) (hdzFY f) (hnuY f)) p

/-- Uniform row diagonal-dominance margin bound `1 ≤ rowDomMargin p` for `fiveDiagMatrix`. -/
theorem one_le_rowDomMargin_fiveDiagMatrix (p : Fin ni × Fin nj) :
    1 ≤ (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).rowDomMargin p :=
  (rowDomMargin_fiveDiagMatrix_eq_one hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY p).ge

/-- **Strict row diagonal dominance of `fiveDiagMatrix`**. -/
theorem isStrictlyRowDiagDominant_fiveDiagMatrix :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_one
    (one_le_rowDomMargin_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY)

/-- **Strict column diagonal dominance of `fiveDiagMatrix`**. -/
theorem isStrictlyColDiagDominant_fiveDiagMatrix :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).IsStrictlyColDiagDominant :=
  (isHermitian_fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY
    nuFaceY).isStrictlyColDiagDominant_iff.mpr
    (isStrictlyRowDiagDominant_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY)

/-- **Varah `ℓ_∞` inverse stability bound**: `‖(fiveDiagMatrix ...)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖`. -/
theorem norm_inv_fiveDiagMatrix_mulVec_le (rhs : Fin ni × Fin nj → ℝ) :
    ‖(fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one
    (one_le_rowDomMargin_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY) rhs

/-- **Symmetric positive definiteness of `fiveDiagMatrix`**. -/
theorem posDef_fiveDiagMatrix :
    (fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY).PosDef := by
  rw [fiveDiagMatrix_def]; exact posDef_fiveDiagStencilMatrix
    (fun f _ ↦ physFaceConductance_nonneg_of_phys hg hdt hdx (hdzX f) (hdzFX f) (hnuX f))
    (fun f _ ↦ physFaceConductance_nonneg_of_phys hg hdt hdy (hdzY f) (hdzFY f) (hnuY f))

/-- **Existence and uniqueness of the five-diagonal free-surface solution**. -/
theorem existsUnique_fiveDiagMatrix_mulVec_eq (rhs : Fin ni × Fin nj → ℝ) :
    let M := fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY
    IsUnit M ∧ 0 < M.det ∧ (∃! etaNext : Fin ni × Fin nj → ℝ, M *ᵥ etaNext = rhs) := by
  have hpos := posDef_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY
  exact ⟨hpos.isUnit, hpos.det_pos, (isStrictlyRowDiagDominant_fiveDiagMatrix
    hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY).mulVec_bijective.existsUnique rhs⟩

/-- **Conjugate Gradient exact finite termination** in `ni * nj ≤ k` iterations. -/
theorem cgIterate_fiveDiagMatrix_eq_exact (rhs : Fin ni × Fin nj → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin ni × Fin nj)) {k : ℕ} (hk : ni * nj ≤ k) :
    let M := fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY
    let b := WithLp.toLp 2 rhs
    M.cgIterate b x₀ k = M⁻¹.toEuclideanLin b ∧ M *ᵥ (M.cgIterate b x₀ k).ofLp = rhs := by
  dsimp only; set M := fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY
  have hpos := posDef_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY
  have hcg := Matrix.cgIterate_eq_of_card_le hpos (WithLp.toLp 2 rhs) x₀ (by simpa using hk)
  refine ⟨hcg, ?_⟩; rw [hcg]; change M *ᵥ (M⁻¹ *ᵥ rhs) = rhs
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hpos.isUnit),
    Matrix.one_mulVec]

/-- **Conjugate Gradient Chebyshev energy-norm contraction** on nonempty grids (`0 < ni`, `0 < nj`).
-/
theorem energyNorm_cgIterate_fiveDiagMatrix_le_chebyshev (hni : 0 < ni) (hnj : 0 < nj)
    (b x₀ : EuclideanSpace ℝ (Fin ni × Fin nj)) (k : ℕ) :
    let M := fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY
    let x_star := M⁻¹.toEuclideanLin b
    M.energyNorm (M.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt M.l2CondNumber - 1) / (Real.sqrt M.l2CondNumber + 1)) ^ k *
        M.energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin ni × Fin nj) := ⟨(⟨0, hni⟩, ⟨0, hnj⟩)⟩
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
    (posDef_fiveDiagMatrix hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY) b x₀ k

end PhysicalGridMatrix

end FiveDiagProperties

/-! ### 4. End-to-End Semi-Implicit Coupled Ocean Time-Step Existence and Uniqueness -/

section CoupledStep

variable {ni nj nk : ℕ}

section CoupledDefs

variable (g dt dx dy : ℝ)
  (dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
  (dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ)
  (uCurr explicitX : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
  (tauWX tauBX : Fin (ni + 1) × Fin nj → ℝ)
  (dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
  (dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ)
  (vCurr explicitY : Fin ni × Fin (nj + 1) → Fin nk → ℝ)
  (tauWY tauBY : Fin ni × Fin (nj + 1) → ℝ)

/-- Recovered staggered $x$-face velocity field: backward-sweep affine elevation formula on interior
$x$-faces and `0` on outer west/east basin walls. -/
noncomputable def recoverHorizVelX (etaNext : Fin ni × Fin nj → ℝ)
    (f : Fin (ni + 1) × Fin nj) : Fin nk → ℝ :=
  if hf : IsInteriorXFace f then
    physColOmega1 dt (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f) (tauWX f) (tauBX f) +
      (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) •
        physColOmega2 g dt dx (dzX f) (dzFaceX f) (nuFaceX f)
  else 0
theorem recoverHorizVelX_def (etaNext : Fin ni × Fin nj → ℝ) (f : Fin (ni + 1) × Fin nj) :
    recoverHorizVelX g dt dx dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX etaNext f =
      if hf : IsInteriorXFace f then
        physColOmega1 dt (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
          (tauWX f) (tauBX f) +
          (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) •
            physColOmega2 g dt dx (dzX f) (dzFaceX f) (nuFaceX f)
      else 0 := by rfl

/-- Recovered staggered $y$-face velocity field: backward-sweep affine elevation formula on interior
$y$-faces and `0` on outer south/north basin walls. -/
noncomputable def recoverHorizVelY (etaNext : Fin ni × Fin nj → ℝ)
    (f : Fin ni × Fin (nj + 1)) : Fin nk → ℝ :=
  if hf : IsInteriorYFace f then
    physColOmega1 dt (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f) (tauWY f) (tauBY f) +
      (etaNext (topYCell f hf) - etaNext (botYCell f hf)) •
        physColOmega2 g dt dy (dzY f) (dzFaceY f) (nuFaceY f)
  else 0
theorem recoverHorizVelY_def (etaNext : Fin ni × Fin nj → ℝ) (f : Fin ni × Fin (nj + 1)) :
    recoverHorizVelY g dt dy dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaNext f =
      if hf : IsInteriorYFace f then
        physColOmega1 dt (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
          (tauWY f) (tauBY f) +
          (etaNext (topYCell f hf) - etaNext (botYCell f hf)) •
            physColOmega2 g dt dy (dzY f) (dzFaceY f) (nuFaceY f)
      else 0 := by rfl

/-- Coupled semi-implicit 3D ocean time-step specification on `(etaNext, uNext, vNext)`:
column momentum discretization on all interior $x$- and $y$-faces, impermeable outer basin walls,
and discretized depth-integrated continuity across all horizontal cells. -/
def IsCoupledOceanStep (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ)
    (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) : Prop :=
  (∀ f (hf : IsInteriorXFace f),
    colMomentumDiscretization g dt dx (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
      (tauWX f) (tauBX f) (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) (uNext f)) ∧
  IsImpermeableXBoundary uNext ∧
  (∀ f (hf : IsInteriorYFace f),
    colMomentumDiscretization g dt dy (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
      (tauWY f) (tauBY f) (etaNext (topYCell f hf) - etaNext (botYCell f hf)) (vNext f)) ∧
  IsImpermeableYBoundary vNext ∧
  IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext
theorem isCoupledOceanStep_def (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    IsCoupledOceanStep g dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
        dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr etaNext uNext vNext ↔
      (∀ f (hf : IsInteriorXFace f),
        colMomentumDiscretization g dt dx (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
          (tauWX f) (tauBX f) (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) (uNext f)) ∧
      IsImpermeableXBoundary uNext ∧
      (∀ f (hf : IsInteriorYFace f),
        colMomentumDiscretization g dt dy (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
          (tauWY f) (tauBY f) (etaNext (topYCell f hf) - etaNext (botYCell f hf)) (vNext f)) ∧
      IsImpermeableYBoundary vNext ∧
      IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext := Iff.rfl

end CoupledDefs

/-- **Characterization of coupled ocean steps via five-diagonal solver + backward sweep**. -/
theorem isCoupledOceanStep_iff {g dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ}
    {dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ}
    (uCurr explicitX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (tauWX tauBX : Fin (ni + 1) × Fin nj → ℝ)
    {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ}
    (vCurr explicitY : Fin ni × Fin (nj + 1) → Fin nk → ℝ) (tauWY tauBY : Fin ni × Fin (nj + 1) → ℝ)
    (hdt : 0 < dt)
    (hdzX : ∀ f k, 0 < dzX f k) (hdzFX : ∀ f l, 0 < dzFaceX f l) (hnuX : ∀ f l, 0 ≤ nuFaceX f l)
    (hdzY : ∀ f k, 0 < dzY f k) (hdzFY : ∀ f l, 0 < dzFaceY f l) (hnuY : ∀ f l, 0 ≤ nuFaceY f l)
    (etaCurr etaNext : Fin ni × Fin nj → ℝ)
    (uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ) :
    IsCoupledOceanStep g dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
        dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr etaNext uNext vNext ↔
      fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY *ᵥ etaNext =
        fiveDiagRhs dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
          dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr ∧
      uNext = recoverHorizVelX g dt dx dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX etaNext ∧
      vNext = recoverHorizVelY g dt dy dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaNext := by
  have huEq : ((∀ f (hf : IsInteriorXFace f),
        colMomentumDiscretization g dt dx (dzX f) (dzFaceX f) (nuFaceX f) (uCurr f) (explicitX f)
          (tauWX f) (tauBX f) (etaNext (rightXCell f hf) - etaNext (leftXCell f hf)) (uNext f)) ∧
      IsImpermeableXBoundary uNext) ↔
      uNext = recoverHorizVelX g dt dx dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX etaNext := by
    constructor
    · rintro ⟨huI, huB⟩; ext f k; rw [recoverHorizVelX_def]; split_ifs with hf
      · rw [(colMomentumDiscretization_iff_omega hdt (hdzX f) (hdzFX f) (hnuX f) (uCurr f)
          (explicitX f) (tauWX f) (tauBX f) _ (uNext f)).mp (huI f hf),
          physColOmega1_def, physColOmega2_def]
      · exact congr_fun (huB f ((isBoundaryXFace_iff_not_isInteriorXFace f).mpr hf)) k
    · rintro rfl; refine ⟨fun f hf ↦ (colMomentumDiscretization_iff_omega hdt (hdzX f) (hdzFX f)
        (hnuX f) (uCurr f) (explicitX f) (tauWX f) (tauBX f) _ _).mpr ?_, fun f hb ↦ ?_⟩
      · rw [recoverHorizVelX_def]; split_ifs; rw [physColOmega1_def, physColOmega2_def]
      · have := (isBoundaryXFace_iff_not_isInteriorXFace f).mp hb
        rw [recoverHorizVelX_def]; split_ifs; rfl
  have hvEq : ((∀ f (hf : IsInteriorYFace f),
        colMomentumDiscretization g dt dy (dzY f) (dzFaceY f) (nuFaceY f) (vCurr f) (explicitY f)
          (tauWY f) (tauBY f) (etaNext (topYCell f hf) - etaNext (botYCell f hf)) (vNext f)) ∧
      IsImpermeableYBoundary vNext) ↔
      vNext = recoverHorizVelY g dt dy dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaNext := by
    constructor
    · rintro ⟨hvI, hvB⟩; ext f k; rw [recoverHorizVelY_def]; split_ifs with hf
      · rw [(colMomentumDiscretization_iff_omega hdt (hdzY f) (hdzFY f) (hnuY f) (vCurr f)
          (explicitY f) (tauWY f) (tauBY f) _ (vNext f)).mp (hvI f hf),
          physColOmega1_def, physColOmega2_def]
      · exact congr_fun (hvB f ((isBoundaryYFace_iff_not_isInteriorYFace f).mpr hf)) k
    · rintro rfl; refine ⟨fun f hf ↦ (colMomentumDiscretization_iff_omega hdt (hdzY f) (hdzFY f)
        (hnuY f) (vCurr f) (explicitY f) (tauWY f) (tauBY f) _ _).mpr ?_, fun f hb ↦ ?_⟩
      · rw [recoverHorizVelY_def]; split_ifs; rw [physColOmega1_def, physColOmega2_def]
      · have := (isBoundaryYFace_iff_not_isInteriorYFace f).mp hb
        rw [recoverHorizVelY_def]; split_ifs; rfl
  rw [isCoupledOceanStep_def]
  refine ⟨fun ⟨huI, huB, hvI, hvB, hCont⟩ ↦ ?_, fun ⟨hM, hu, hv⟩ ↦ ?_⟩
  · have hu := huEq.mp ⟨huI, huB⟩; have hv := hvEq.mp ⟨hvI, hvB⟩
    exact ⟨(isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec hdt.ne' dzX dzFaceX nuFaceX
      uCurr explicitX tauWX tauBX dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr etaNext
      (fun f hf ↦ by rw [hu, recoverHorizVelX_def]; split_ifs; rfl) huB
      (fun f hf ↦ by rw [hv, recoverHorizVelY_def]; split_ifs; rfl) hvB).mp hCont, hu, hv⟩
  · obtain ⟨huI, huB⟩ := huEq.mpr hu; obtain ⟨hvI, hvB⟩ := hvEq.mpr hv
    exact ⟨huI, huB, hvI, hvB, (isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec hdt.ne'
      dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX dzY dzFaceY nuFaceY vCurr explicitY
      tauWY tauBY etaCurr etaNext
      (fun f hf ↦ by rw [hu, recoverHorizVelX_def]; split_ifs; rfl) huB
      (fun f hf ↦ by rw [hv, recoverHorizVelY_def]; split_ifs; rfl) hvB).mpr hM⟩

/-- **End-to-end existence, uniqueness, and volume conservation of the coupled 3D ocean step**. -/
theorem existsUnique_coupledOceanStep {g dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ}
    {dzFaceX nuFaceX : Fin (ni + 1) × Fin nj → Fin (nk + 1) → ℝ}
    (uCurr explicitX : Fin (ni + 1) × Fin nj → Fin nk → ℝ) (tauWX tauBX : Fin (ni + 1) × Fin nj → ℝ)
    {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {dzFaceY nuFaceY : Fin ni × Fin (nj + 1) → Fin (nk + 1) → ℝ}
    (vCurr explicitY : Fin ni × Fin (nj + 1) → Fin nk → ℝ) (tauWY tauBY : Fin ni × Fin (nj + 1) → ℝ)
    (hg : 0 < g) (hdt : 0 < dt) (hdx : 0 < dx) (hdy : 0 < dy)
    (hdzX : ∀ f k, 0 < dzX f k) (hdzFX : ∀ f l, 0 < dzFaceX f l) (hnuX : ∀ f l, 0 ≤ nuFaceX f l)
    (hdzY : ∀ f k, 0 < dzY f k) (hdzFY : ∀ f l, 0 < dzFaceY f l) (hnuY : ∀ f l, 0 ≤ nuFaceY f l)
    (etaCurr : Fin ni × Fin nj → ℝ) :
    (∃! s : (Fin ni × Fin nj → ℝ) × (Fin (ni + 1) × Fin nj → Fin nk → ℝ) ×
        (Fin ni × Fin (nj + 1) → Fin nk → ℝ),
      IsCoupledOceanStep g dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
        dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr s.1 s.2.1 s.2.2) ∧
    (∀ etaNext uNext vNext,
      IsCoupledOceanStep g dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
        dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr etaNext uNext vNext →
      (∑ p : Fin ni × Fin nj, etaNext p) = ∑ p : Fin ni × Fin nj, etaCurr p) := by
  set rhs := fiveDiagRhs dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
    dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr
  obtain ⟨_, _, etaNext, heta, hetaU⟩ := existsUnique_fiveDiagMatrix_mulVec_eq
    hg hdt hdx hdy hdzX hdzFX hnuX hdzY hdzFY hnuY rhs
  refine ⟨⟨(etaNext,
      recoverHorizVelX g dt dx dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX etaNext,
      recoverHorizVelY g dt dy dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaNext),
    (isCoupledOceanStep_iff uCurr explicitX tauWX tauBX vCurr explicitY tauWY tauBY
      hdt hdzX hdzFX hnuX hdzY hdzFY hnuY etaCurr etaNext _ _).mpr ⟨heta, rfl, rfl⟩, ?_⟩,
    fun eta' u' v' hstep ↦ sum_etaNext_eq_sum_etaCurr_of_isDiscreteDepthContinuity hdt.ne'
      hstep.2.2.2.2 hstep.2.1 hstep.2.2.2.1⟩
  rintro ⟨eta', u', v'⟩ hstep
  obtain ⟨hM, rfl, rfl⟩ := (isCoupledOceanStep_iff uCurr explicitX tauWX tauBX
    vCurr explicitY tauWY tauBY hdt hdzX hdzFX hnuX hdzY hdzFY hnuY etaCurr eta' u' v').mp hstep
  have heq := hetaU eta' hM; subst heq; rfl

end CoupledStep

/-! ### 5. Vertical Velocity Reconstruction and Vertical Difference Sign Discrepancy -/

section VerticalVelocity

variable {ni nj nk : ℕ}

/-- Horizontal velocity divergence `(uRight k - uLeft k) / dx + (vTop k - vBot k) / dy` across
layer `k` of a water-column cell. -/
noncomputable def cellHorizDiv (dx dy : ℝ) (uRight uLeft vTop vBot : Fin nk → ℝ) (k : Fin nk) : ℝ :=
  (uRight k - uLeft k) / dx + (vTop k - vBot k) / dy
theorem cellHorizDiv_def (dx dy : ℝ) (uRight uLeft vTop vBot : Fin nk → ℝ) (k : Fin nk) :
    cellHorizDiv dx dy uRight uLeft vTop vBot k =
      (uRight k - uLeft k) / dx + (vTop k - vBot k) / dy := by rfl
@[simp, grind =] theorem cellHorizDiv_apply (dx dy : ℝ) (uRight uLeft vTop vBot : Fin nk → ℝ)
    (k : Fin nk) : cellHorizDiv dx dy uRight uLeft vTop vBot k =
      (uRight k - uLeft k) / dx + (vTop k - vBot k) / dy := by rfl

/-- Three-dimensional discrete cell continuity balance `horizDiv k + (w k.castSucc - w k.succ) /
dzCell k = 0` with upward vertical coordinate $z$ and layers ordered top-to-bottom. -/
def IsCellVertContinuity (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ) (k : Fin nk) :
    Prop := horizDiv k + (w k.castSucc - w k.succ) / dzCell k = 0
theorem isCellVertContinuity_def (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ)
    (k : Fin nk) : IsCellVertContinuity dzCell horizDiv w k ↔
      horizDiv k + (w k.castSucc - w k.succ) / dzCell k = 0 := Iff.rfl

/-- Column vertical-velocity boundary-value problem: impermeable flat bed `w (Fin.last nk) = 0`
together with `IsCellVertContinuity` in every layer `k : Fin nk`. -/
def IsColumnVertContinuity (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ) : Prop :=
  w (Fin.last nk) = 0 ∧ ∀ k : Fin nk, IsCellVertContinuity dzCell horizDiv w k
theorem isColumnVertContinuity_def (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ) :
    IsColumnVertContinuity dzCell horizDiv w ↔
      w (Fin.last nk) = 0 ∧ ∀ k : Fin nk, IsCellVertContinuity dzCell horizDiv w k := Iff.rfl

/-- Upward-integrated vertical velocity at horizontal layer interfaces `l : Fin (nk + 1)` starting
from `w (Fin.last nk) = 0` at the impermeable flat bed. -/
def reconstructVertVel (dzCell horizDiv : Fin nk → ℝ) (l : Fin (nk + 1)) : ℝ :=
  -∑ k : Fin nk, if l.1 ≤ k.1 then dzCell k * horizDiv k else 0
theorem reconstructVertVel_def (dzCell horizDiv : Fin nk → ℝ) (l : Fin (nk + 1)) :
    reconstructVertVel dzCell horizDiv l =
      -∑ k : Fin nk, if l.1 ≤ k.1 then dzCell k * horizDiv k else 0 := by rfl

@[simp, grind =] theorem reconstructVertVel_last (dzCell horizDiv : Fin nk → ℝ) :
    reconstructVertVel dzCell horizDiv (Fin.last nk) = 0 := by
  rw [reconstructVertVel_def]
  have h0 : (∑ k : Fin nk, if (Fin.last nk).1 ≤ k.1 then dzCell k * horizDiv k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [Fin.val_last]
  rw [h0, neg_zero]

@[simp, grind =] theorem reconstructVertVel_castSucc (dzCell horizDiv : Fin nk → ℝ) (k : Fin nk) :
    reconstructVertVel dzCell horizDiv k.castSucc =
      reconstructVertVel dzCell horizDiv k.succ - dzCell k * horizDiv k := by
  simp only [reconstructVertVel_def, Fin.val_castSucc, Fin.val_succ]
  have hdiff : ∀ j : Fin nk, (if k.1 ≤ j.1 then dzCell j * horizDiv j else 0) -
      (if k.1 + 1 ≤ j.1 then dzCell j * horizDiv j else 0) =
      if j = k then dzCell k * horizDiv k else 0 := fun j ↦ by
    rcases eq_or_ne j k with rfl | hne
    · simp
    · have : j.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
      split_ifs <;> first | omega | ring
  have hsum : (∑ j : Fin nk, ((if k.1 ≤ j.1 then dzCell j * horizDiv j else 0) -
      if k.1 + 1 ≤ j.1 then dzCell j * horizDiv j else 0)) =
      ∑ j : Fin nk, if j = k then dzCell k * horizDiv k else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hdiff j
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum; linarith

@[simp, grind =] theorem reconstructVertVel_zero (dzCell horizDiv : Fin nk → ℝ) :
    reconstructVertVel dzCell horizDiv 0 = -(dzCell ⬝ᵥ horizDiv) := by
  simp [reconstructVertVel_def, dotProduct]

/-- **Existence and uniqueness of vertical velocity reconstruction** when `dzCell k ≠ 0`. -/
theorem existsUnique_columnVertContinuity {dzCell horizDiv : Fin nk → ℝ}
    (hdz : ∀ k : Fin nk, dzCell k ≠ 0) :
    IsColumnVertContinuity dzCell horizDiv (reconstructVertVel dzCell horizDiv) ∧
      ∀ w : Fin (nk + 1) → ℝ, IsColumnVertContinuity dzCell horizDiv w →
        w = reconstructVertVel dzCell horizDiv := by
  refine ⟨⟨reconstructVertVel_last dzCell horizDiv, fun k ↦ ?_⟩, fun w ⟨hwLast, hwCell⟩ ↦ ?_⟩
  · rw [isCellVertContinuity_def, reconstructVertVel_castSucc]; have := hdz k; field_simp; ring
  · ext l
    suffices ∀ m : ℕ, ∀ l : Fin (nk + 1), nk - l.1 = m →
        w l = reconstructVertVel dzCell horizDiv l from this (nk - l.1) l rfl
    intro m; induction m with
    | zero =>
        intro l hl; rw [show l = Fin.last nk from Fin.ext (by have := l.2; dsimp; omega),
          hwLast, reconstructVertVel_last]
    | succ m ih =>
        intro l hl; let k : Fin nk := ⟨l.1, by omega⟩
        have hk := hwCell k; rw [isCellVertContinuity_def] at hk
        have hmul : dzCell k * (horizDiv k + (w k.castSucc - w k.succ) / dzCell k) = 0 := by
          rw [hk, mul_zero]
        have hdiv := mul_div_cancel₀ (w k.castSucc - w k.succ) (hdz k)
        rw [show l = k.castSucc from Fin.ext rfl,
          show w k.castSucc = w k.succ - dzCell k * horizDiv k by linarith,
          reconstructVertVel_castSucc, ih k.succ (by dsimp [k]; omega)]

/-- **Kinematic free-surface consistency**: `reconstructVertVel` at surface `0` equals
`(etaNext p - etaCurr p) / dt`. -/
theorem reconstructVertVel_zero_eq_eta_diff_div_dt {dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {p : Fin ni × Fin nj} (dzCell : Fin nk → ℝ)
    (hxR : dzX (p.1.succ, p.2) = dzCell) (hxL : dzX (p.1.castSucc, p.2) = dzCell)
    (hyT : dzY (p.1, p.2.succ) = dzCell) (hyB : dzY (p.1, p.2.castSucc) = dzCell)
    (hCont : cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p) :
    reconstructVertVel dzCell
        (cellHorizDiv dx dy (uNext (p.1.succ, p.2)) (uNext (p.1.castSucc, p.2))
          (vNext (p.1, p.2.succ)) (vNext (p.1, p.2.castSucc))) 0 =
      (etaNext p - etaCurr p) / dt := by
  rw [reconstructVertVel_zero]; rw [cellDepthContinuityEq_def, hxR, hxL, hyT, hyB] at hCont
  have hdot : dzCell ⬝ᵥ cellHorizDiv dx dy (uNext (p.1.succ, p.2)) (uNext (p.1.castSucc, p.2))
        (vNext (p.1, p.2.succ)) (vNext (p.1, p.2.castSucc)) =
      (dzCell ⬝ᵥ uNext (p.1.succ, p.2) - dzCell ⬝ᵥ uNext (p.1.castSucc, p.2)) / dx +
      (dzCell ⬝ᵥ vNext (p.1, p.2.succ) - dzCell ⬝ᵥ vNext (p.1, p.2.castSucc)) / dy := by
    simp only [dotProduct, cellHorizDiv_apply, mul_add, mul_div_assoc', mul_sub,
      Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  linarith

/-- Printed vertical continuity relation using reversed `(w_{k+1/2} - w_{k-1/2}) / Δz_k`. -/
def IsCellVertContinuityPrinted (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ)
    (k : Fin nk) : Prop := horizDiv k + (w k.succ - w k.castSucc) / dzCell k = 0
theorem isCellVertContinuityPrinted_def (dzCell horizDiv : Fin nk → ℝ) (w : Fin (nk + 1) → ℝ)
    (k : Fin nk) : IsCellVertContinuityPrinted dzCell horizDiv w k ↔
      horizDiv k + (w k.succ - w k.castSucc) / dzCell k = 0 := Iff.rfl

/-- Vertical velocity obtained from the printed vertical difference (`-reconstructVertVel`). -/
def reconstructVertVelPrinted (dzCell horizDiv : Fin nk → ℝ) (l : Fin (nk + 1)) : ℝ :=
  ∑ k : Fin nk, if l.1 ≤ k.1 then dzCell k * horizDiv k else 0
theorem reconstructVertVelPrinted_def (dzCell horizDiv : Fin nk → ℝ) (l : Fin (nk + 1)) :
    reconstructVertVelPrinted dzCell horizDiv l =
      ∑ k : Fin nk, if l.1 ≤ k.1 then dzCell k * horizDiv k else 0 := by rfl

@[simp, grind =] theorem reconstructVertVelPrinted_eq_neg (dzCell horizDiv : Fin nk → ℝ)
    (l : Fin (nk + 1)) :
    reconstructVertVelPrinted dzCell horizDiv l = -reconstructVertVel dzCell horizDiv l := by
  rw [reconstructVertVelPrinted_def, reconstructVertVel_def, neg_neg]

/-- `reconstructVertVelPrinted` satisfies `IsCellVertContinuityPrinted` and yields the negated
free-surface kinematic rate `-(etaNext p - etaCurr p) / dt` at `0 : Fin (nk + 1)`. -/
theorem reconstructVertVelPrinted_zero_eq_neg_eta_diff_div_dt {dt dx dy : ℝ}
    {dzX : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {dzY : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {etaCurr etaNext : Fin ni × Fin nj → ℝ}
    {uNext : Fin (ni + 1) × Fin nj → Fin nk → ℝ} {vNext : Fin ni × Fin (nj + 1) → Fin nk → ℝ}
    {p : Fin ni × Fin nj} (dzCell : Fin nk → ℝ) (hdz : ∀ k : Fin nk, dzCell k ≠ 0)
    (hxR : dzX (p.1.succ, p.2) = dzCell) (hxL : dzX (p.1.castSucc, p.2) = dzCell)
    (hyT : dzY (p.1, p.2.succ) = dzCell) (hyB : dzY (p.1, p.2.castSucc) = dzCell)
    (hCont : cellDepthContinuityEq dt dx dy dzX dzY etaCurr etaNext uNext vNext p) :
    let hdiv := cellHorizDiv dx dy (uNext (p.1.succ, p.2)) (uNext (p.1.castSucc, p.2))
      (vNext (p.1, p.2.succ)) (vNext (p.1, p.2.castSucc))
    reconstructVertVelPrinted dzCell hdiv (Fin.last nk) = 0 ∧
      (∀ k : Fin nk, IsCellVertContinuityPrinted dzCell hdiv
        (reconstructVertVelPrinted dzCell hdiv) k) ∧
      reconstructVertVelPrinted dzCell hdiv 0 = -((etaNext p - etaCurr p) / dt) := by
  dsimp only; refine ⟨by simp, fun k ↦ ?_, ?_⟩
  · rw [isCellVertContinuityPrinted_def, reconstructVertVelPrinted_eq_neg,
      reconstructVertVelPrinted_eq_neg, reconstructVertVel_castSucc]
    have := hdz k; field_simp; ring
  · rw [reconstructVertVelPrinted_eq_neg,
      reconstructVertVel_zero_eq_eta_diff_div_dt dzCell hxR hxL hyT hyB hCont]

/-- **Concrete vertical-difference sign-discrepancy witness**: on a positive-parameter `2 × 1 × 1`
grid with rising free surface `(etaNext (0, 0) - etaCurr (0, 0)) / dt = 1`, `reconstructVertVel`
gives surface vertical velocity `+1` whereas `reconstructVertVelPrinted` gives `-1 ≠ +1`. -/
theorem reconstructVertVelPrinted_sign_discrepancy_witness :
    let dt : ℝ := 1; let dx : ℝ := 1; let dy : ℝ := 1; let dzCell : Fin 1 → ℝ := ![2]
    let dzX : Fin 3 × Fin 1 → Fin 1 → ℝ := fun _ ↦ dzCell
    let dzY : Fin 2 × Fin 2 → Fin 1 → ℝ := fun _ ↦ dzCell
    let etaCurr : Fin 2 × Fin 1 → ℝ := fun _ ↦ 0
    let etaNext : Fin 2 × Fin 1 → ℝ := fun p ↦ if p = (0, 0) then 1 else -1
    let uNext : Fin 3 × Fin 1 → Fin 1 → ℝ := fun f ↦ if f = (1, 0) then ![-((1 : ℝ) / 2)] else 0
    let vNext : Fin 2 × Fin 2 → Fin 1 → ℝ := 0
    let hdiv := cellHorizDiv dx dy (uNext (1, 0)) (uNext (0, 0)) (vNext (0, 1)) (vNext (0, 0))
    IsDiscreteDepthContinuity dt dx dy dzX dzY etaCurr etaNext uNext vNext ∧
      IsImpermeableXBoundary uNext ∧ IsImpermeableYBoundary vNext ∧
      reconstructVertVel dzCell hdiv 0 = 1 ∧ reconstructVertVelPrinted dzCell hdiv 0 = -1 ∧
      reconstructVertVelPrinted dzCell hdiv 0 ≠ reconstructVertVel dzCell hdiv 0 := by
  dsimp only
  set uNext : Fin 3 × Fin 1 → Fin 1 → ℝ := fun f ↦ if f = (1, 0) then ![-((1 : ℝ) / 2)] else 0
  set vNext : Fin 2 × Fin 2 → Fin 1 → ℝ := 0
  set hdiv := cellHorizDiv 1 1 (uNext (1, 0)) (uNext (0, 0)) (vNext (0, 1)) (vNext (0, 0))
  have h4 : reconstructVertVel ![2] hdiv 0 = 1 := by
    simp [hdiv, uNext, vNext, reconstructVertVel_def, cellHorizDiv_apply]
  have h5 : reconstructVertVelPrinted ![2] hdiv 0 = -1 := by
    rw [reconstructVertVelPrinted_eq_neg, h4]
  refine ⟨?_, ?_, ?_, h4, h5, by rw [h5, h4]; norm_num⟩
  · rintro ⟨i, j⟩; fin_cases j; fin_cases i <;>
      simp [uNext, vNext, cellDepthContinuityEq_def, dotProduct]
  · rintro ⟨fi, j⟩ hb; fin_cases j; fin_cases fi <;> simp_all [uNext, IsBoundaryXFace]
  · rintro ⟨i, fj⟩ _; rfl

end VerticalVelocity

/-! ### 6. Concrete Non-Degenerate 3D Viscous Staggered Ocean Basin Witness -/

section ConcreteBasinWitness

/-- **Concrete `2 × 2 × 2` viscous staggered ocean-basin witness**: instantiates a genuinely
three-dimensional (`ni = 2, nj = 2, nk = 2`) basin with positive eddy viscosity (`nuFace _ 1 = 1`),
wind stress, and initial elevation mound, verifying simultaneous satisfiability of all coupled
five-diagonal SPD/CG, horizontal velocity recovery, volume conservation, sparsity, and vertical
velocity reconstruction hypotheses. -/
theorem twoByTwoByTwo_viscous_basin_witness :
    let g : ℝ := 10; let dt : ℝ := 1; let dx : ℝ := 2; let dy : ℝ := 2
    let dzCell : Fin 2 → ℝ := ![2, 2]; let dzFace : Fin 3 → ℝ := ![2, 2, 2]
    let nuFace : Fin 3 → ℝ := ![0, 1, 0]
    let dzX : Fin 3 × Fin 2 → Fin 2 → ℝ := fun _ ↦ dzCell
    let dzFaceX : Fin 3 × Fin 2 → Fin 3 → ℝ := fun _ ↦ dzFace
    let nuFaceX : Fin 3 × Fin 2 → Fin 3 → ℝ := fun _ ↦ nuFace
    let uCurr : Fin 3 × Fin 2 → Fin 2 → ℝ := 0; let explicitX : Fin 3 × Fin 2 → Fin 2 → ℝ := 0
    let tauWX : Fin 3 × Fin 2 → ℝ := fun f ↦ if f = (1, 0) then 6 else 0
    let tauBX : Fin 3 × Fin 2 → ℝ := 0
    let dzY : Fin 2 × Fin 3 → Fin 2 → ℝ := fun _ ↦ dzCell
    let dzFaceY : Fin 2 × Fin 3 → Fin 3 → ℝ := fun _ ↦ dzFace
    let nuFaceY : Fin 2 × Fin 3 → Fin 3 → ℝ := fun _ ↦ nuFace
    let vCurr : Fin 2 × Fin 3 → Fin 2 → ℝ := 0; let explicitY : Fin 2 × Fin 3 → Fin 2 → ℝ := 0
    let tauWY : Fin 2 × Fin 3 → ℝ := 0; let tauBY : Fin 2 × Fin 3 → ℝ := 0
    let etaCurr : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 2 else 0
    let M := fiveDiagMatrix g dt dx dy dzX dzFaceX nuFaceX dzY dzFaceY nuFaceY
    let rhs := fiveDiagRhs dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
      dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr
    0 < nuFaceX (1, 0) 1 ∧ M.IsSymm ∧ M.IsStrictlyRowDiagDominant ∧ M.PosDef ∧
      M (0, 0) (1, 0) < 0 ∧ M (0, 0) (0, 1) < 0 ∧ M (0, 0) (1, 1) = 0 ∧
      ∃! s : (Fin 2 × Fin 2 → ℝ) × (Fin 3 × Fin 2 → Fin 2 → ℝ) × (Fin 2 × Fin 3 → Fin 2 → ℝ),
        IsCoupledOceanStep g dt dx dy dzX dzFaceX nuFaceX uCurr explicitX tauWX tauBX
          dzY dzFaceY nuFaceY vCurr explicitY tauWY tauBY etaCurr s.1 s.2.1 s.2.2 ∧
        (M.cgIterate (WithLp.toLp 2 rhs) 0 4).ofLp = s.1 ∧
        (∑ p : Fin 2 × Fin 2, s.1 p) = 2 ∧
        ∃! w : Fin 3 → ℝ, IsColumnVertContinuity dzCell
          (cellHorizDiv dx dy (s.2.1 (1, 0)) (s.2.1 (0, 0)) (s.2.2 (0, 1)) (s.2.2 (0, 0))) w := by
  dsimp only
  have hg : (0 : ℝ) < 10 := by norm_num
  have hdt : (0 : ℝ) < 1 := by norm_num
  have hdx : (0 : ℝ) < 2 := by norm_num
  have hdz : ∀ k : Fin 2, (0 : ℝ) < (![2, 2] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hdzF : ∀ l : Fin 3, (0 : ℝ) < (![2, 2, 2] : Fin 3 → ℝ) l := fun l ↦ by
    fin_cases l <;> norm_num
  have hnu : ∀ l : Fin 3, (0 : ℝ) ≤ (![0, 1, 0] : Fin 3 → ℝ) l := fun l ↦ by
    fin_cases l <;> norm_num
  have hcond : 0 < physFaceConductance 10 1 2 ![2, 2] ![2, 2, 2] ![0, 1, 0] :=
    physFaceConductance_pos (by decide) hg hdt hdx hdz hdzF hnu
  obtain ⟨⟨s, hs, hsU⟩, hvol⟩ := existsUnique_coupledOceanStep
    (0 : Fin 3 × Fin 2 → Fin 2 → ℝ) (0 : Fin 3 × Fin 2 → Fin 2 → ℝ)
    (fun f : Fin 3 × Fin 2 ↦ if f = (1, 0) then (6 : ℝ) else 0) (0 : Fin 3 × Fin 2 → ℝ)
    (0 : Fin 2 × Fin 3 → Fin 2 → ℝ) (0 : Fin 2 × Fin 3 → Fin 2 → ℝ)
    (0 : Fin 2 × Fin 3 → ℝ) (0 : Fin 2 × Fin 3 → ℝ)
    hg hdt hdx hdx (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu)
    (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu)
    (fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then (2 : ℝ) else 0)
  have hdom := isStrictlyRowDiagDominant_fiveDiagMatrix (ni := 2) (nj := 2) hg hdt hdx hdx
    (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu) (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu)
  refine ⟨by norm_num, isSymm_fiveDiagMatrix _ _ _ _ _ _ _ _ _ _, hdom,
    posDef_fiveDiagMatrix hg hdt hdx hdx (fun _ ↦ hdz) (fun _ ↦ hdzF)
      (fun _ ↦ hnu) (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu),
    ?_, ?_, fiveDiagMatrix_apply_eq_zero_of_l1Dist_gt_one _ _ _ _ _ _ _ _ _ _ (by decide),
    ⟨s, ⟨hs, ?_, ?_, ?_⟩, fun s' hs' ↦ hsU s' hs'.1⟩⟩
  · rw [fiveDiagMatrix_def, fiveDiagStencilMatrix_apply]; simp; linarith
  · rw [fiveDiagMatrix_def, fiveDiagStencilMatrix_apply]; simp; linarith
  · obtain ⟨hMs, _, _⟩ := (isCoupledOceanStep_iff _ _ _ _ _ _ _ _ hdt (fun _ ↦ hdz) (fun _ ↦ hdzF)
      (fun _ ↦ hnu) (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu) _ s.1 s.2.1 s.2.2).mp hs
    obtain ⟨_, hcgM⟩ := cgIterate_fiveDiagMatrix_eq_exact (ni := 2) (nj := 2) hg hdt hdx hdx
      (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu) (fun _ ↦ hdz) (fun _ ↦ hdzF) (fun _ ↦ hnu)
      _ 0 (k := 4) (by decide)
    exact hdom.mulVec_bijective.1 (hcgM.trans hMs.symm)
  · rw [hvol s.1 s.2.1 s.2.2 hs, Fintype.sum_prod_type]; simp [Fin.sum_univ_two]
  · obtain ⟨hw, hwU⟩ := existsUnique_columnVertContinuity (horizDiv := cellHorizDiv 2 2
      (s.2.1 (1, 0)) (s.2.1 (0, 0)) (s.2.2 (0, 1)) (s.2.2 (0, 0))) fun k ↦ (hdz k).ne'
    exact ⟨_, hw, hwU⟩

end ConcreteBasinWitness

end Papers.arxiv_2408_00990
