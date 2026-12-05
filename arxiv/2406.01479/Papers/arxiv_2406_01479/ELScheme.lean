module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.PiolaReynolds
public import PaperLib.NumericalAnalysis.SemiLagrangian.MeanShiftRemap
public import Papers.arxiv_2406_01479.WenoZQAccuracy
public import Papers.arxiv_2406_01479.DiffusionMatrix
public import Papers.arxiv_2406_01479.TimeTableaus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Non-Splitting Eulerian–Lagrangian WENO Scheme: Diffusion, IMEX, and Nonlinear Extension

Formalization of the fully discrete non-splitting Eulerian–Lagrangian Runge–Kutta finite-volume WENO
(EL-RK-FV-WENO) scheme for linear and nonlinear two-dimensional convection–diffusion equations in
Sections 2.1, 2.2.2, 2.2.3, and 2.3 of Zheng, Cai, Qiu, and Qiu (`arXiv:2406.01479v1`):

1. **Section 2.1 First-Order `IMEX(1,1,1)` Scheme**:
   implicit-diffusion / explicit-convection linear system `imex111LinearSystem`, equivalent update
   equation `imex111StepUpdate_iff`, unconditional unique solvability (`existsUnique_imex111Step`),
   and discrete total mass conservation (`imex111Step_mass_conservation`).
2. **Section 2.2.2 Diffusion Reconstruction and Deformed-Cell Integral (`\label{sec:diff_source}`
   Steps 2–3)**:
   discrete finite-volume Laplacian recovery `reconstructedCellDiff` with quantitative
   $\mathcal{O}(h^4 + \delta (dx^{-2} + dy^{-2}))$ perturbation-accuracy bound
   (`abs_reconstructedCellDiff_sub_exactCellAvg_le`), Step 2 central quadratic reconstruction
   `laplacianReconPoly` (`q_0` applied to `D Ū`) with $L^\infty$ third-order accuracy transfer, and
   Step 3 deformed-cell diffusion integral `elDeformedDiffusionIntegral` and scaled source
   `elDeformedDiffusionTerm` with quantitative integration error bound.
3. **Section 2.2.3 High-Order `IMEX(1,2,2)` and `IMEX(2,3,3)` Time Discretizations**:
   shifted characteristic space-time region `imex122ShiftedRegion`
   ($\widetilde{\widetilde{\Omega}}_{i,j}$), `imex122Stage1System` and `imex122Stage2System`
   (both explicit midpoint form and implicit $\theta$-weighted form), unconditional unique
   solvability (`existsUnique_imex122Stage1`, `existsUnique_imex122Stage2`), discrete total mass
   conservation (`imex122Stage1_mass_conservation`, `imex122Stage2_mass_conservation`), and
   third-order `imex233StageSystem` unique solvability and mass conservation
   (`existsUnique_imex233Stage`, `imex233Stage_mass_conservation`).
4. **Section 2.3 Nonlinear Scalar Conservation–Diffusion–Reaction Extension
   (`\label{sec:nonlinear}`, Modifications 1–2)**:
   exact moving-cell balance laws with reaction source (`hasDerivWithinAt_nonlinearELFV_integral`,
   `hasDerivAt_nonlinearELFV_integral`), Rankine–Hugoniot wave speed (`rankineHugoniotSpeed`) and
   vertex-averaged / $Q^1$-interpolated modified characteristic velocities (`nonlinearCornerVel`,
   `nonlinearModifiedVelocity`), intermediate-stage predicted flux velocity
   (`predictedStageFluxVel`), implicit/explicit source step conservation, and pure Lagrangian exact
   mass conservation (`hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero`).

## Main declarations

* Section 2.1 (`IMEX(1,1,1)`):
  `Papers.arxiv_2406_01479.imex111LinearSystem`,
  `Papers.arxiv_2406_01479.imex111StepUpdate`,
  `Papers.arxiv_2406_01479.imex111StepUpdate_iff`,
  `Papers.arxiv_2406_01479.existsUnique_imex111Step`,
  `Papers.arxiv_2406_01479.imex111Step_mass_conservation`.
* Section 2.2.2 (Diffusion Steps 2–3):
  `Papers.arxiv_2406_01479.reconstructedCellDiff`,
  `Papers.arxiv_2406_01479.abs_reconstructedCellDiff_sub_exactCellAvg_le`,
  `Papers.arxiv_2406_01479.laplacianReconPoly`,
  `Papers.arxiv_2406_01479.rectCellAvg_laplacianReconPoly`,
  `Papers.arxiv_2406_01479.abs_laplacianReconPoly_sub_exactLaplacian2D_le`,
  `Papers.arxiv_2406_01479.elDeformedDiffusionIntegral`,
  `Papers.arxiv_2406_01479.elDeformedDiffusionTerm`,
  `Papers.arxiv_2406_01479.abs_elDeformedDiffusionTerm_sub_exact_le`.
* Section 2.2.3 (`IMEX(1,2,2)` and `IMEX(2,3,3)`):
  `Papers.arxiv_2406_01479.imex122ShiftedSlice`,
  `Papers.arxiv_2406_01479.imex122ShiftedRegion`,
  `Papers.arxiv_2406_01479.imex122Stage1System`,
  `Papers.arxiv_2406_01479.imex122Stage2ExplicitUpdate`,
  `Papers.arxiv_2406_01479.imex122Stage2System`,
  `Papers.arxiv_2406_01479.existsUnique_imex122Stage1`,
  `Papers.arxiv_2406_01479.existsUnique_imex122Stage2`,
  `Papers.arxiv_2406_01479.imex122Stage1_mass_conservation`,
  `Papers.arxiv_2406_01479.imex122Stage2_mass_conservation`,
  `Papers.arxiv_2406_01479.imex233StageSystem`,
  `Papers.arxiv_2406_01479.existsUnique_imex233Stage`,
  `Papers.arxiv_2406_01479.imex233Stage_mass_conservation`.
* Section 2.3 (Nonlinear extension, Modifications 1–2):
  `Papers.arxiv_2406_01479.hasDerivWithinAt_nonlinearELFV_integral`,
  `Papers.arxiv_2406_01479.hasDerivAt_nonlinearELFV_integral`,
  `Papers.arxiv_2406_01479.rankineHugoniotSpeed`,
  `Papers.arxiv_2406_01479.rankineHugoniotSpeed_diag`,
  `Papers.arxiv_2406_01479.rankineHugoniotSpeed_symm`,
  `Papers.arxiv_2406_01479.rankineHugoniotSpeed_mul_sub`,
  `Papers.arxiv_2406_01479.nonlinearCornerVel`,
  `Papers.arxiv_2406_01479.nonlinearModifiedVelocity`,
  `Papers.arxiv_2406_01479.predictedStageFluxVel`,
  `Papers.arxiv_2406_01479.hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero`.

## Source correspondence

* `method.tex`:
  * Section 2.1 (`\label{sec:first_order_EL_scheme}`, lines 97–118):
    `imex111LinearSystem`, `imex111StepUpdate`, `existsUnique_imex111Step`,
    `imex111Step_mass_conservation`.
  * Section 2.2.2 (`\label{sec:diff_source}` Steps 2–3, lines 346–357): `reconstructedCellDiff`,
    `abs_reconstructedCellDiff_sub_exactCellAvg_le`, `laplacianReconPoly`,
    `elDeformedDiffusionIntegral`, `elDeformedDiffusionTerm`,
    `abs_elDeformedDiffusionTerm_sub_exact_le`.
  * Section 2.2.3 (`\label{sec:IMEX}`, lines 455–522, `IMEX(2,3,3)`): `imex122ShiftedSlice`,
    `imex122ShiftedRegion`,
    `imex122Stage1System`, `imex122Stage2ExplicitUpdate`, `imex122Stage2System`,
    `existsUnique_imex122Stage1`, `existsUnique_imex122Stage2`,
    `imex122Stage1_mass_conservation`, `imex122Stage2_mass_conservation`,
    `imex233StageSystem`, `existsUnique_imex233Stage`, `imex233Stage_mass_conservation`.
  * Section 2.3 (`\label{sec:nonlinear}`, lines 527–563,
    Modifications 1–2): `hasDerivWithinAt_nonlinearELFV_integral`,
    `hasDerivAt_nonlinearELFV_integral`, `rankineHugoniotSpeed`, `nonlinearCornerVel`,
    `nonlinearModifiedVelocity`, `predictedStageFluxVel`,
    `hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

open Filter MeasureTheory Set NumericalAnalysis Matrix
open scoped BigOperators Topology

/-! ### 1. Section 2.1: First-Order `IMEX(1,1,1)` Scheme -/

section FirstOrderIMEX111

/-- Implicit linear system `M (I - dt * ε • D) *ᵥ U^{n+1} = U_tilde^n + dt • F_tilde` for the
first-order forward–backward Euler `IMEX(1,1,1)` scheme. -/
def imex111LinearSystem (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ) : Prop :=
  (cellMassMatrix area *
      (1 - (dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next =
    remappedMass + dt • convectiveFlux

theorem imex111LinearSystem_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ) :
    imex111LinearSystem Nx Ny dx dy dt ε area remappedMass convectiveFlux U_next ↔
      (cellMassMatrix area *
          (1 - (dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next =
        remappedMass + dt • convectiveFlux :=
  Iff.rfl

/-- Unsplit evolutionary form `M *ᵥ U^{n+1} = U_tilde^n + dt • F_tilde + (dt * ε) • (M * D) *ᵥ U`
printed in `\label{eq:scheme_IMEX111}` (`method.tex`, line 104). -/
def imex111StepUpdate (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ) : Prop :=
  cellMassMatrix area *ᵥ U_next =
    remappedMass + dt • convectiveFlux +
      (dt * ε) • ((cellMassMatrix area * periodicDiffMatrix2D Nx Ny dx dy) *ᵥ U_next)

theorem imex111StepUpdate_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ) :
    imex111StepUpdate Nx Ny dx dy dt ε area remappedMass convectiveFlux U_next ↔
      cellMassMatrix area *ᵥ U_next =
        remappedMass + dt • convectiveFlux +
          (dt * ε) • ((cellMassMatrix area * periodicDiffMatrix2D Nx Ny dx dy) *ᵥ U_next) :=
  Iff.rfl

/-- Algebraic equivalence between the evolutionary form (`\label{eq:scheme_IMEX111}`, line 104) and
the factored implicit linear system (`method.tex`, line 114), anchored to `imex111Tableau`. -/
theorem imex111StepUpdate_iff (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ) :
    imex111StepUpdate Nx Ny dx dy dt ε area remappedMass convectiveFlux U_next ↔
      imex111LinearSystem Nx Ny dx dy dt ε area remappedMass convectiveFlux U_next := by
  rw [imex111StepUpdate_def, imex111LinearSystem_def]
  have hlhs : (cellMassMatrix area *
        (1 - (dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next =
      cellMassMatrix area *ᵥ U_next -
        (dt * ε) • ((cellMassMatrix area * periodicDiffMatrix2D Nx Ny dx dy) *ᵥ U_next) := by
    rw [mul_sub, mul_one, Matrix.mul_smul, sub_mulVec, smul_mulVec]
  rw [hlhs, sub_eq_iff_eq_add]

/-- The diagonal implicit weight of `imex111Tableau` equals `1`, matching the factor `1 * dt * ε`
in `imex111LinearSystem`. -/
theorem imex111Tableau_implicit_weight_eq_one :
    imex111Tableau.implicit.matrix 1 1 = 1 :=
  rfl

/-- **Unconditional unique solvability of `IMEX(1,1,1)`**: for any `0 ≤ dt`, `0 ≤ ε`, and positive
cell areas `0 < area p`, `imex111LinearSystem` admits a unique solution `U_next`. -/
theorem existsUnique_imex111Step (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (remappedMass convectiveFlux : ZMod Nx × ZMod Ny → ℝ) :
    ∃! U_next : ZMod Nx × ZMod Ny → ℝ,
      imex111LinearSystem Nx Ny dx dy dt ε area remappedMass convectiveFlux U_next := by
  simpa only [imex111LinearSystem_def, one_mul] using
    existsUnique_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D_mulVec
      Nx Ny dx dy (θ := 1) zero_le_one hdt hε harea (remappedMass + dt • convectiveFlux)

/-- **Global discrete mass conservation of `IMEX(1,1,1)`**: on a uniform periodic grid with cell
area `dx * dy`, when the explicit convective boundary fluxes cancel globally
(`∑ p, convectiveFlux p = 0`), the total discrete mass `∑ p, (dx * dy) * U_next p` equals the
remapped Lagrangian mass `∑ p, remappedMass p`. -/
theorem imex111Step_mass_conservation (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    {remappedMass convectiveFlux U_next : ZMod Nx × ZMod Ny → ℝ}
    (hflux : ∑ p : ZMod Nx × ZMod Ny, convectiveFlux p = 0)
    (hstep : imex111LinearSystem Nx Ny dx dy dt ε (fun _ ↦ dx * dy)
      remappedMass convectiveFlux U_next) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U_next p =
      ∑ p : ZMod Nx × ZMod Ny, remappedMass p := by
  rw [imex111LinearSystem_def, ← one_mul dt, mul_assoc (1 : ℝ) dt ε, one_mul] at hstep
  have h1 : (cellMassMatrix (fun _ : ZMod Nx × ZMod Ny ↦ dx * dy) *
      (1 - (1 * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next =
      remappedMass + dt • convectiveFlux := by
    simpa only [one_mul] using hstep
  have hsum := sum_uniform_mul_eq_of_solve Nx Ny dx dy 1 dt ε h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hflux, mul_zero, add_zero] at hsum
  rw [Finset.mul_sum] at hsum
  exact hsum

end FirstOrderIMEX111

/-! ### 2. Section 2.2.2: Diffusion Reconstruction and Deformed-Cell Integral -/

section DiffusionReconstruction

/-- Step 1 discrete cell-average Laplacian recovery `ΔŪ_{i,j} = fvLaplacian5Pt dx dy Ubar i j`
applied to numerical cell averages `Ubar : ℤ → ℤ → ℝ` (`method.tex`, lines 324–344). -/
noncomputable def reconstructedCellDiff (dx dy : ℝ) (Ubar : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fvLaplacian5Pt dx dy Ubar i j

theorem reconstructedCellDiff_def (dx dy : ℝ) (Ubar : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconstructedCellDiff dx dy Ubar i j = fvLaplacian5Pt dx dy Ubar i j :=
  rfl

private lemma abs_fivePointSecondDeriv_le_of_abs_le {h δ : ℝ} (hh : 0 < h)
    {eM2 eM1 e0 eP1 eP2 : ℝ}
    (hM2 : |eM2| ≤ δ) (hM1 : |eM1| ≤ δ) (h0 : |e0| ≤ δ) (hP1 : |eP1| ≤ δ) (hP2 : |eP2| ≤ δ) :
    |fivePointSecondDeriv h eM2 eM1 e0 eP1 eP2| ≤ (16 / 3) * δ / h ^ 2 := by
  rw [fivePointSecondDeriv_def, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
  have htri1 := abs_sub
    (-(1 / 12) * eM2 + (4 / 3) * eM1 - (5 / 2) * e0 + (4 / 3) * eP1) ((1 / 12) * eP2)
  have htri2 := abs_add_le
    (-(1 / 12) * eM2 + (4 / 3) * eM1 - (5 / 2) * e0) ((4 / 3) * eP1)
  have htri3 := abs_sub (-(1 / 12) * eM2 + (4 / 3) * eM1) ((5 / 2) * e0)
  have htri4 := abs_add_le (-(1 / 12) * eM2) ((4 / 3) * eM1)
  simp only [abs_mul, abs_neg, neg_mul] at htri1 htri2 htri3 htri4
  norm_num at htri1 htri2 htri3 htri4
  simp only [neg_mul]
  linarith

/-- **Quantitative fourth-order + perturbation accuracy of `reconstructedCellDiff`**: for any
`ContDiff ℝ 6 u`, positive spacings `0 < dx`, `0 < dy`, sixth-derivative bounds `Mx6`, `My6`, and
cell-average perturbation `|Ubar p q - exactCellAvg dx dy u p q| ≤ δ`, `reconstructedCellDiff`
approximates `exactCellAvg dx dy (exactLaplacian2D u) i j` within
`(Mx6 / 90) * dx^4 + (My6 / 90) * dy^4 + (16 / 3) * δ * (1 / dx^2 + 1 / dy^2)`. -/
theorem abs_reconstructedCellDiff_sub_exactCellAvg_le {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    {dx dy Mx6 My6 δ : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hMx6 : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun x ↦ u (x, p.2)) p.1| ≤ Mx6)
    (hMy6 : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun y ↦ u (p.1, y)) p.2| ≤ My6)
    {Ubar : ℤ → ℤ → ℝ}
    (hpert : ∀ p q : ℤ, |Ubar p q - exactCellAvg dx dy u p q| ≤ δ) (i j : ℤ) :
    |reconstructedCellDiff dx dy Ubar i j - exactCellAvg dx dy (exactLaplacian2D u) i j| ≤
      (Mx6 / 90) * dx ^ 4 + (My6 / 90) * dy ^ 4 +
        (16 / 3) * δ * (1 / dx ^ 2 + 1 / dy ^ 2) := by
  set Uex := exactCellAvg dx dy u
  set E : ℤ → ℤ → ℝ := fun p q ↦ Ubar p q - Uex p q
  have hUbar_eq : Ubar = fun p q ↦ Uex p q + E p q :=
    funext fun p ↦ funext fun q ↦ (add_sub_cancel (Uex p q) (Ubar p q)).symm
  have hlin : reconstructedCellDiff dx dy Ubar i j =
      fvLaplacian5Pt dx dy Uex i j + fvLaplacian5Pt dx dy E i j := by
    rw [reconstructedCellDiff_def, hUbar_eq, fvLaplacian5Pt_add]
  have htrunc := abs_fvLaplacian5Pt_sub_exactCellAvg_le hu hdx hdy hMx6 hMy6 i j
  have hEx := abs_fivePointSecondDeriv_le_of_abs_le hdx
    (hpert (i - 2) j) (hpert (i - 1) j) (hpert i j) (hpert (i + 1) j) (hpert (i + 2) j)
  have hEy := abs_fivePointSecondDeriv_le_of_abs_le hdy
    (hpert i (j - 2)) (hpert i (j - 1)) (hpert i j) (hpert i (j + 1)) (hpert i (j + 2))
  have hE_tot : |fvLaplacian5Pt dx dy E i j| ≤
      (16 / 3) * δ * (1 / dx ^ 2 + 1 / dy ^ 2) := by
    rw [fvLaplacian5Pt_def]
    calc |fivePointSecondDeriv dx (E (i - 2) j) (E (i - 1) j) (E i j) (E (i + 1) j) (E (i + 2) j) +
            fivePointSecondDeriv dy (E i (j - 2)) (E i (j - 1)) (E i j)
              (E i (j + 1)) (E i (j + 2))|
        ≤ (16 / 3) * δ / dx ^ 2 + (16 / 3) * δ / dy ^ 2 :=
          (abs_add_le _ _).trans (add_le_add hEx hEy)
      _ = (16 / 3) * δ * (1 / dx ^ 2 + 1 / dy ^ 2) := by ring
  rw [hlin, show fvLaplacian5Pt dx dy Uex i j + fvLaplacian5Pt dx dy E i j -
      exactCellAvg dx dy (exactLaplacian2D u) i j =
      (fvLaplacian5Pt dx dy Uex i j - exactCellAvg dx dy (exactLaplacian2D u) i j) +
        fvLaplacian5Pt dx dy E i j by ring]
  exact (abs_add_le _ _).trans (add_le_add htrunc hE_tot)

/-- Step 2 diffusion reconstruction polynomial `Δu^{rec}_{i,j}(x, y) := q_0(x, y)` constructed from
the nine recovered Laplacian cell averages around `(i, j)` using `wenoZQOptPoly` (`method.tex`,
lines 346–349). -/
noncomputable def laplacianReconPoly (xi yj dx dy : ℝ) (Ubar : ℤ → ℤ → ℝ) (i j : ℤ)
    (p : ℝ × ℝ) : ℝ :=
  wenoZQOptPoly xi yj dx dy
    (fun s ↦ reconstructedCellDiff dx dy Ubar
      (i + (wenoZQStencilOffset s).1) (j + (wenoZQStencilOffset s).2)) p

theorem laplacianReconPoly_def (xi yj dx dy : ℝ) (Ubar : ℤ → ℤ → ℝ) (i j : ℤ) (p : ℝ × ℝ) :
    laplacianReconPoly xi yj dx dy Ubar i j p =
      wenoZQOptPoly xi yj dx dy
        (fun s ↦ reconstructedCellDiff dx dy Ubar
          (i + (wenoZQStencilOffset s).1) (j + (wenoZQStencilOffset s).2)) p :=
  rfl

/-- Exact Eulerian cell-average conservation of `laplacianReconPoly`: its integral average over
`eulerianCellCenterRect xi yj dx dy` equals `reconstructedCellDiff dx dy Ubar i j`. -/
theorem rectCellAvg_laplacianReconPoly (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (Ubar : ℤ → ℤ → ℝ) (i j : ℤ) :
    rectCellAvg xi yj dx dy (laplacianReconPoly xi yj dx dy Ubar i j) =
      reconstructedCellDiff dx dy Ubar i j := by
  let dbar : Fin 9 → ℝ := fun s ↦
    reconstructedCellDiff dx dy Ubar
      (i + (wenoZQStencilOffset s).1) (j + (wenoZQStencilOffset s).2)
  have hmem := wenoZQOptCoeffs_mem_crossSet xi yj hdx hdy dbar 4 (by decide)
  rw [show laplacianReconPoly xi yj dx dy Ubar i j = wenoZQOptPoly xi yj dx dy dbar from
    funext fun p ↦ laplacianReconPoly_def xi yj dx dy Ubar i j p]
  simpa only [wenoZQOptPoly_def, wenoZQStencilAvg_four, dbar,
    wenoZQStencilOffset_four, add_zero] using hmem

private lemma abs_wenoZQOptPoly_pert_le (xi yj : ℝ) {dx dy η : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hη : 0 ≤ η)
    {d₁ d₂ : Fin 9 → ℝ} (hd : ∀ s : Fin 9, |d₁ s - d₂ s| ≤ η)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |wenoZQOptPoly xi yj dx dy d₁ p - wenoZQOptPoly xi yj dx dy d₂ p| ≤ 4 * η := by
  rw [mem_eulerianCellCenterRect] at hp
  have hμ : |(p.1 - xi) / dx| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdx, div_le_iff₀ hdx]
    exact abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hν : |(p.2 - yj) / dy| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdy, div_le_iff₀ hdy]
    exact abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hb3 : |wenoZQBasis xi yj dx dy 3 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_three, abs_le]
    have hsq : ((p.1 - xi) / dx) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs ((p.1 - xi) / dx)]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
    constructor <;> linarith [sq_nonneg ((p.1 - xi) / dx)]
  have hb4 : |wenoZQBasis xi yj dx dy 4 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_four, abs_mul]
    nlinarith [abs_nonneg ((p.1 - xi) / dx), abs_nonneg ((p.2 - yj) / dy)]
  have hb5 : |wenoZQBasis xi yj dx dy 5 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_five, abs_le]
    have hsq : ((p.2 - yj) / dy) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs ((p.2 - yj) / dy)]; exact pow_le_pow_left₀ (abs_nonneg _) hν 2
    constructor <;> linarith [sq_nonneg ((p.2 - yj) / dy)]
  set e : Fin 9 → ℝ := d₁ - d₂
  have hsub : wenoZQOptPoly xi yj dx dy d₁ p - wenoZQOptPoly xi yj dx dy d₂ p =
      wenoZQPolyEval xi yj dx dy (wenoZQOptCoeffs e) p := by
    rw [wenoZQOptPoly_def, wenoZQOptPoly_def, ← wenoZQPolyEval_sub]
    congr 1; ext l; exact (wenoZQOptCoeffs_sub d₁ d₂ l).symm
  have he : ∀ s : Fin 9, |e s| ≤ η := hd
  have hc0 : |wenoZQOptCoeffs e 0| ≤ η := he 4
  have hc1 : |wenoZQOptCoeffs e 1| ≤ η := by
    rw [wenoZQOptCoeffs_one_idx, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (e 5) (e 3), he 5, he 3]
  have hc2 : |wenoZQOptCoeffs e 2| ≤ η := by
    rw [wenoZQOptCoeffs_two_idx, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (e 7) (e 1), he 7, he 1]
  have hc3 : |wenoZQOptCoeffs e 3| ≤ 2 * η := by
    rw [wenoZQOptCoeffs_three_idx, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have ht1 := abs_add_le (e 3 - 2 * e 4) (e 5)
    have ht2 := abs_sub (e 3) (2 * e 4)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at ht2
    linarith [he 3, he 4, he 5]
  have hc4 : |wenoZQOptCoeffs e 4| ≤ η := by
    rw [wenoZQOptCoeffs_four_idx, abs_div, show |(4 : ℝ)| = 4 by norm_num]
    have ht1 := abs_add_le (e 8 - e 6 - e 2) (e 0)
    have ht2 := abs_sub (e 8 - e 6) (e 2)
    have ht3 := abs_sub (e 8) (e 6)
    linarith [he 8, he 6, he 2, he 0]
  have hc5 : |wenoZQOptCoeffs e 5| ≤ 2 * η := by
    rw [wenoZQOptCoeffs_five_idx, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have ht1 := abs_add_le (e 1 - 2 * e 4) (e 7)
    have ht2 := abs_sub (e 1) (2 * e 4)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at ht2
    linarith [he 1, he 4, he 7]
  rw [hsub, wenoZQPolyEval_def]
  have htri := Finset.abs_sum_le_sum_abs
    (fun l : Fin 6 ↦ wenoZQOptCoeffs e l * wenoZQBasis xi yj dx dy l p) Finset.univ
  refine htri.trans ?_
  simp only [Fin.sum_univ_six, abs_mul, wenoZQBasis_zero, wenoZQBasis_one, wenoZQBasis_two]
  have hm1 : |wenoZQOptCoeffs e 1| * |(p.1 - xi) / dx| ≤ η * (1 / 2) :=
    mul_le_mul hc1 hμ (abs_nonneg _) hη
  have hm2 : |wenoZQOptCoeffs e 2| * |(p.2 - yj) / dy| ≤ η * (1 / 2) :=
    mul_le_mul hc2 hν (abs_nonneg _) hη
  have hm3 : |wenoZQOptCoeffs e 3| * |wenoZQBasis xi yj dx dy 3 p| ≤ (2 * η) * (1 / 4) :=
    mul_le_mul hc3 hb3 (abs_nonneg _) (by positivity)
  have hm4 : |wenoZQOptCoeffs e 4| * |wenoZQBasis xi yj dx dy 4 p| ≤ η * (1 / 4) :=
    mul_le_mul hc4 hb4 (abs_nonneg _) hη
  have hm5 : |wenoZQOptCoeffs e 5| * |wenoZQBasis xi yj dx dy 5 p| ≤ (2 * η) * (1 / 4) :=
    mul_le_mul hc5 hb5 (abs_nonneg _) (by positivity)
  have h1 : |(1 : ℝ)| = 1 := by norm_num
  rw [h1]; linarith

/-- **Pointwise third-order + stencil accuracy of `laplacianReconPoly`**: when
`Δu = exactLaplacian2D u` is $C^3$ with third-derivative bound `M₃_lap` and the nine stencil values
of `reconstructedCellDiff dx dy Ubar` approximate the exact stencil averages of `Δu` within `η`,
`laplacianReconPoly` approximates `exactLaplacian2D u p` within `3 * M₃_lap * (dx + dy)^3 + 4 * η`
on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_laplacianReconPoly_sub_exactLaplacian2D_le {u : ℝ × ℝ → ℝ}
    (xi yj : ℝ) {dx dy M₃_lap η : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hM₃ : 0 ≤ M₃_lap) (hη : 0 ≤ η) (hlap : ContDiff ℝ 3 (exactLaplacian2D u))
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
        |partialDeriv2D l₁ l₂ (exactLaplacian2D u) q| ≤ M₃_lap)
    {Ubar : ℤ → ℤ → ℝ} {i j : ℤ}
    (hsten : ∀ s : Fin 9,
      |reconstructedCellDiff dx dy Ubar
          (i + (wenoZQStencilOffset s).1) (j + (wenoZQStencilOffset s).2) -
        wenoZQStencilAvg xi yj dx dy (exactLaplacian2D u) s| ≤ η)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |laplacianReconPoly xi yj dx dy Ubar i j p - exactLaplacian2D u p| ≤
      3 * M₃_lap * (dx + dy) ^ 3 + 4 * η := by
  have hpert := abs_wenoZQOptPoly_pert_le xi yj hdx hdy hη hsten hp
  have hex := abs_wenoZQOptPoly_sub_le xi yj hdx hdy hM₃ hlap hder3 hp
  rw [laplacianReconPoly_def]
  set p1 := wenoZQOptPoly xi yj dx dy
    (fun s ↦ reconstructedCellDiff dx dy Ubar
      (i + (wenoZQStencilOffset s).1) (j + (wenoZQStencilOffset s).2)) p
  set p2 := wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy (exactLaplacian2D u)) p
  calc |p1 - exactLaplacian2D u p|
      = |(p1 - p2) + (p2 - exactLaplacian2D u p)| := by ring_nf
    _ ≤ |p1 - p2| + |p2 - exactLaplacian2D u p| := abs_add_le _ _
    _ ≤ 4 * η + 3 * M₃_lap * (dx + dy) ^ 3 := add_le_add hpert hex
    _ = 3 * M₃_lap * (dx + dy) ^ 3 + 4 * η := by ring

/-- Step 3 deformed-cell diffusion integral `Δũ_{i,j} := ∬_{K} Δu^{rec}(x, y) dx dy` over the
Lagrangian cell `K = Ĩ_{i,j}(t)`. -/
noncomputable def elDeformedDiffusionIntegral (K : Set (ℝ × ℝ)) (lapRec : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in K, lapRec p

theorem elDeformedDiffusionIntegral_def (K : Set (ℝ × ℝ)) (lapRec : ℝ × ℝ → ℝ) :
    elDeformedDiffusionIntegral K lapRec = ∫ p in K, lapRec p :=
  rfl

/-- Step 3 viscosity-scaled deformed-cell diffusion functional `G̃_{i,j} := ε * ∬_{K} Δu^{rec}`
(`\label{eq:EL_FV_diffussion_approx}`, `method.tex`, line 354). -/
noncomputable def elDeformedDiffusionTerm (ε : ℝ) (K : Set (ℝ × ℝ)) (lapRec : ℝ × ℝ → ℝ) : ℝ :=
  ε * elDeformedDiffusionIntegral K lapRec

theorem elDeformedDiffusionTerm_def (ε : ℝ) (K : Set (ℝ × ℝ)) (lapRec : ℝ × ℝ → ℝ) :
    elDeformedDiffusionTerm ε K lapRec = ε * elDeformedDiffusionIntegral K lapRec :=
  rfl

/-- Quantitative error bound for `elDeformedDiffusionTerm`: if
`|lapRec p - exactLaplacian2D u p| ≤ δ` across `K`, then
`|G̃_{i,j} - ε * ∫_K Δu| ≤ |ε| * δ * volume.real K`. -/
theorem abs_elDeformedDiffusionTerm_sub_exact_le (ε : ℝ) {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    {lapRec u : ℝ × ℝ → ℝ} (hrec : IntegrableOn lapRec K volume)
    (hlap : IntegrableOn (exactLaplacian2D u) K volume)
    {δ : ℝ} (herr : ∀ p ∈ K, |lapRec p - exactLaplacian2D u p| ≤ δ) :
    |elDeformedDiffusionTerm ε K lapRec - ε * ∫ p in K, exactLaplacian2D u p| ≤
      |ε| * δ * volume.real K := by
  rw [elDeformedDiffusionTerm_def, elDeformedDiffusionIntegral_def, ← mul_sub,
    ← integral_sub hrec hlap, abs_mul]
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ δ) K volume := integrableOn_const (hs := hK_fin)
  have hae : ∀ᵐ p ∂volume.restrict K, ‖lapRec p - exactLaplacian2D u p‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK_meas] with p hp
    simpa only [Real.norm_eq_abs] using herr p hp
  have hint : |∫ p in K, (lapRec p - exactLaplacian2D u p)| ≤ δ * volume.real K := by
    calc |∫ p in K, (lapRec p - exactLaplacian2D u p)|
        = ‖∫ p in K, (lapRec p - exactLaplacian2D u p)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in K, ‖lapRec p - exactLaplacian2D u p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, δ := integral_mono_ae (hrec.sub hlap).norm hc hae
      _ = δ * volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left hint (abs_nonneg ε)).trans_eq (mul_assoc _ _ _).symm

end DiffusionReconstruction

/-! ### 3. Section 2.2.3: High-Order `IMEX(1,2,2)` and `IMEX(2,3,3)` Discretizations -/

section HighOrderIMEX

/-- Spatial slice `Ĩ_{i,j}(t + dt / 2) = bilinearDeformMap α β ((t + dt / 2) - t_{n+1}) '' I_{i,j}`
of the auxiliary characteristic region `Ω̃̃_{i,j}` at time `t ∈ [t_n, t_n + dt / 2]`, anchored at
`t = t_n + dt / 2` to the Eulerian cell `I_{i,j}` (`method.tex`, line 502, Fig. 3(b)). -/
noncomputable def imex122ShiftedSlice (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt t : ℝ) :
    Set (ℝ × ℝ) :=
  bilinearDeformMap α β (t - (tn + dt / 2)) '' rectSet xL xR yB yT

theorem imex122ShiftedSlice_def (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt t : ℝ) :
    imex122ShiftedSlice xL xR yB yT α β tn dt t =
      bilinearDeformMap α β (t - (tn + dt / 2)) '' rectSet xL xR yB yT :=
  rfl

/-- At the intermediate stage time `t = tn + dt / 2`, `imex122ShiftedSlice` coincides identically
with the fixed Eulerian cell `rectSet xL xR yB yT` (`Fig. 3(b)`, `method.tex`, lines 491 & 502). -/
@[simp, grind =]
theorem imex122ShiftedSlice_at_half (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt : ℝ) :
    imex122ShiftedSlice xL xR yB yT α β tn dt (tn + dt / 2) = rectSet xL xR yB yT := by
  simp [imex122ShiftedSlice_def]

/-- At `t = tn`, `imex122ShiftedSlice` equals the half-step backward-deformed cell
`bilinearDeformMap α β (-(dt / 2)) '' rectSet xL xR yB yT`
(`Ũ̃^n` integration domain in line 518). -/
theorem imex122ShiftedSlice_at_tn (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt : ℝ) :
    imex122ShiftedSlice xL xR yB yT α β tn dt tn =
      bilinearDeformMap α β (-(dt / 2)) '' rectSet xL xR yB yT := by
  rw [imex122ShiftedSlice_def, show tn - (tn + dt / 2) = -(dt / 2) by ring]

/-- Shifted characteristic space-time tube
`Ω̃̃_{i,j} = {(q, t) | t ∈ [t_n, t_n + dt / 2] ∧ q ∈ imex122ShiftedSlice ... t}` (`method.tex`,
line 502). -/
def imex122ShiftedRegion (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt : ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  {qt | qt.2 ∈ Set.Icc tn (tn + dt / 2) ∧
    qt.1 ∈ imex122ShiftedSlice xL xR yB yT α β tn dt qt.2}

theorem imex122ShiftedRegion_def (xL xR yB yT : ℝ) (α β : ℝ × ℝ → ℝ) (tn dt : ℝ) :
    imex122ShiftedRegion xL xR yB yT α β tn dt =
      {qt | qt.2 ∈ Set.Icc tn (tn + dt / 2) ∧
        qt.1 ∈ imex122ShiftedSlice xL xR yB yT α β tn dt qt.2} :=
  rfl

/-- Stage 1 implicit linear system of `IMEX(1,2,2)` (`\label{eq:scheme_IMEX122_1}`, line 513):
`M (I - ((1 / 2) * dt * ε) • D) *ᵥ U^{(1)} = U_tildetilde^n + (dt / 2) • F_tildetilde^n`,
corresponding to `imex122Tableau.implicit.matrix 1 1 = 1 / 2` and
`imex122Tableau.explicit.matrix 1 0 = 1 / 2`. -/
def imex122Stage1System (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area shiftedRemappedMass shiftedFlux U_stage1 : ZMod Nx × ZMod Ny → ℝ) : Prop :=
  (cellMassMatrix area *
      (1 - ((1 / 2) * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_stage1 =
    shiftedRemappedMass + (dt / 2) • shiftedFlux

theorem imex122Stage1System_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area shiftedRemappedMass shiftedFlux U_stage1 : ZMod Nx × ZMod Ny → ℝ) :
    imex122Stage1System Nx Ny dx dy dt ε area shiftedRemappedMass shiftedFlux U_stage1 ↔
      (cellMassMatrix area *
          (1 - ((1 / 2) * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_stage1 =
        shiftedRemappedMass + (dt / 2) • shiftedFlux :=
  Iff.rfl

/-- Stage 2 explicit midpoint update of `IMEX(1,2,2)` as printed in `\label{eq:scheme_IMEX122_2}`
(`method.tex`, line 514, matching `imex122Tableau.implicit.matrix = !![0, 0; 0, 1/2]` and
`weights = ![0, 1]`): `M *ᵥ U^{n+1} = U_tilde^n + dt • F_tilde(U^{(1)}) + dt • G_tilde(U^{(1)})`. -/
def imex122Stage2ExplicitUpdate (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (area remappedMass stage1Flux stage1Diff U_next : ZMod Nx × ZMod Ny → ℝ) (dt : ℝ) : Prop :=
  cellMassMatrix area *ᵥ U_next = remappedMass + dt • stage1Flux + dt • stage1Diff

theorem imex122Stage2ExplicitUpdate_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (area remappedMass stage1Flux stage1Diff U_next : ZMod Nx × ZMod Ny → ℝ) (dt : ℝ) :
    imex122Stage2ExplicitUpdate Nx Ny area remappedMass stage1Flux stage1Diff U_next dt ↔
      cellMassMatrix area *ᵥ U_next = remappedMass + dt • stage1Flux + dt • stage1Diff :=
  Iff.rfl

/-- Stage 2 implicit trapezoidal/midpoint diffusion linear system with implicit parameter
`θ = 1 / 2` in `M (I - ((1 / 2) * dt * ε) • D) *ᵥ U^{n+1} = rhs`, covering Crank–Nicolson /
implicit Stage-2 diffusion coupling. -/
def imex122Stage2System (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area rhs U_next : ZMod Nx × ZMod Ny → ℝ) : Prop :=
  (cellMassMatrix area *
      (1 - ((1 / 2) * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next = rhs

theorem imex122Stage2System_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area rhs U_next : ZMod Nx × ZMod Ny → ℝ) :
    imex122Stage2System Nx Ny dx dy dt ε area rhs U_next ↔
      (cellMassMatrix area *
          (1 - ((1 / 2) * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_next = rhs :=
  Iff.rfl

/-- **Unconditional unique solvability of `IMEX(1,2,2)` Stage 1**. -/
theorem existsUnique_imex122Stage1 (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (shiftedRemappedMass shiftedFlux : ZMod Nx × ZMod Ny → ℝ) :
    ∃! U_stage1 : ZMod Nx × ZMod Ny → ℝ,
      imex122Stage1System Nx Ny dx dy dt ε area shiftedRemappedMass shiftedFlux U_stage1 :=
  existsUnique_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D_mulVec
    Nx Ny dx dy (θ := imex122Tableau.implicit.matrix 1 1) (by norm_num) hdt hε harea
    (shiftedRemappedMass + (dt / 2) • shiftedFlux)

/-- **Unconditional unique solvability of `IMEX(1,2,2)` Stage 2** (`imex122Stage2System`). -/
theorem existsUnique_imex122Stage2 (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (rhs : ZMod Nx × ZMod Ny → ℝ) :
    ∃! U_next : ZMod Nx × ZMod Ny → ℝ,
      imex122Stage2System Nx Ny dx dy dt ε area rhs U_next :=
  existsUnique_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D_mulVec
    Nx Ny dx dy (θ := 1 / 2) (by norm_num) hdt hε harea rhs

/-- Unique solvability of the printed Stage 2 diagonal update for
any positive cell areas `0 < area p`. -/
theorem existsUnique_imex122Stage2ExplicitUpdate (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (remappedMass stage1Flux stage1Diff : ZMod Nx × ZMod Ny → ℝ) (dt : ℝ) :
    ∃! U_next : ZMod Nx × ZMod Ny → ℝ,
      imex122Stage2ExplicitUpdate Nx Ny area remappedMass stage1Flux stage1Diff U_next dt := by
  set rhs := remappedMass + dt • stage1Flux + dt • stage1Diff
  refine ⟨fun p ↦ rhs p / area p, ?_, fun V hV ↦ ?_⟩
  · dsimp only; rw [imex122Stage2ExplicitUpdate_def]; ext p
    rw [cellMassMatrix_mulVec, mul_div_cancel₀ _ (harea p).ne']
  · dsimp only at hV; rw [imex122Stage2ExplicitUpdate_def] at hV; ext p
    have hp := congrFun hV p
    rw [cellMassMatrix_mulVec] at hp
    exact eq_div_of_mul_eq (harea p).ne' (by linarith)

/-- **Global discrete mass conservation of `IMEX(1,2,2)` Stage 1**: when the shifted convective
boundary fluxes sum to zero, `∑ p, (dx * dy) * U_stage1 p = ∑ p, shiftedRemappedMass p`. -/
theorem imex122Stage1_mass_conservation (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    {shiftedRemappedMass shiftedFlux U_stage1 : ZMod Nx × ZMod Ny → ℝ}
    (hflux : ∑ p : ZMod Nx × ZMod Ny, shiftedFlux p = 0)
    (hstage1 : imex122Stage1System Nx Ny dx dy dt ε (fun _ ↦ dx * dy)
      shiftedRemappedMass shiftedFlux U_stage1) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U_stage1 p =
      ∑ p : ZMod Nx × ZMod Ny, shiftedRemappedMass p := by
  have hsum := sum_uniform_mul_eq_of_solve Nx Ny dx dy (1 / 2) dt ε hstage1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hflux, mul_zero, add_zero] at hsum
  rw [Finset.mul_sum] at hsum
  exact hsum

/-- **Global discrete mass conservation of `IMEX(1,2,2)` Stage 2** (`imex122Stage2System`):
`∑ p, (dx * dy) * U_next p = ∑ p, rhs p` (and in particular equals `∑ p, remappedMass p` when
`rhs = remappedMass + dt • convFlux + ((1 / 2) * dt * ε) • (M * D *ᵥ U_prev)` with conservative
flux `∑ p, convFlux p = 0`). -/
theorem imex122Stage2_mass_conservation (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    {remappedMass convFlux U_prev U_next : ZMod Nx × ZMod Ny → ℝ}
    (hflux : ∑ p : ZMod Nx × ZMod Ny, convFlux p = 0)
    (hstage2 : imex122Stage2System Nx Ny dx dy dt ε (fun _ ↦ dx * dy)
      (remappedMass + dt • convFlux +
        ((1 / 2) * dt * ε) • ((cellMassMatrix (fun _ ↦ dx * dy) *
          periodicDiffMatrix2D Nx Ny dx dy) *ᵥ U_prev)) U_next) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U_next p =
      ∑ p : ZMod Nx × ZMod Ny, remappedMass p := by
  have hsum := sum_uniform_mul_eq_of_solve Nx Ny dx dy (1 / 2) dt ε hstage2
  rw [← mulVec_mulVec] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cellMassMatrix_mulVec,
    Finset.sum_add_distrib, ← Finset.mul_sum, hflux, sum_periodicDiffMatrix2D_mulVec,
    mul_zero, add_zero] at hsum
  rw [Finset.mul_sum] at hsum
  exact hsum

/-- Global discrete mass conservation of the printed Stage 2 update
whenever both convective fluxes and deformed-cell diffusion integrals sum to zero
(`∑ p, stage1Flux p = 0` and `∑ p, stage1Diff p = 0`, which holds when `{Ĩ_{i,j}(t^n)}` partitions
the periodic domain and `Δu^{rec}` is integrated exactly across the partition). -/
theorem imex122Stage2ExplicitUpdate_mass_conservation (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy dt : ℝ) {remappedMass stage1Flux stage1Diff U_next : ZMod Nx × ZMod Ny → ℝ}
    (hflux : ∑ p : ZMod Nx × ZMod Ny, stage1Flux p = 0)
    (hdiff : ∑ p : ZMod Nx × ZMod Ny, stage1Diff p = 0)
    (hupd : imex122Stage2ExplicitUpdate Nx Ny (fun _ ↦ dx * dy)
      remappedMass stage1Flux stage1Diff U_next dt) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U_next p =
      ∑ p : ZMod Nx × ZMod Ny, remappedMass p := by
  have hsum : ∑ p, (cellMassMatrix (fun _ : ZMod Nx × ZMod Ny ↦ dx * dy) *ᵥ U_next) p =
      ∑ p, (remappedMass + dt • stage1Flux + dt • stage1Diff) p := by rw [hupd]
  simp only [cellMassMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hflux, hdiff, mul_zero, add_zero] at hsum
  rw [Finset.mul_sum] at hsum
  exact hsum

/-- Implicit DIRK stage linear system of the third-order `IMEX(2,3,3)` scheme (`method.tex`,
line 521; `imex233Tableau` with diagonal entry `imex233Gamma = (3 + √3) / 6`). -/
def imex233StageSystem (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area rhs U_stage : ZMod Nx × ZMod Ny → ℝ) : Prop :=
  (cellMassMatrix area *
      (1 - (imex233Gamma * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_stage = rhs

theorem imex233StageSystem_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    (area rhs U_stage : ZMod Nx × ZMod Ny → ℝ) :
    imex233StageSystem Nx Ny dx dy dt ε area rhs U_stage ↔
      (cellMassMatrix area *
          (1 - (imex233Gamma * dt * ε) • periodicDiffMatrix2D Nx Ny dx dy)) *ᵥ U_stage = rhs :=
  Iff.rfl

/-- **Unconditional unique solvability of each implicit stage of `IMEX(2,3,3)`** using
`imex233Gamma_pos` (`0 < (3 + √3) / 6`). -/
theorem existsUnique_imex233Stage (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ)
    {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    {area : ZMod Nx × ZMod Ny → ℝ} (harea : ∀ p, 0 < area p)
    (rhs : ZMod Nx × ZMod Ny → ℝ) :
    ∃! U_stage : ZMod Nx × ZMod Ny → ℝ,
      imex233StageSystem Nx Ny dx dy dt ε area rhs U_stage :=
  existsUnique_cellMassMatrix_mul_one_sub_smul_periodicDiffMatrix2D_mulVec
    Nx Ny dx dy imex233Gamma_pos.le hdt hε harea rhs

/-- Discrete total mass conservation for each implicit `IMEX(2,3,3)` stage solve on uniform
grids. -/
theorem imex233Stage_mass_conservation (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy dt ε : ℝ)
    {rhs U_stage : ZMod Nx × ZMod Ny → ℝ}
    (hstage : imex233StageSystem Nx Ny dx dy dt ε (fun _ ↦ dx * dy) rhs U_stage) :
    ∑ p : ZMod Nx × ZMod Ny, (dx * dy) * U_stage p = ∑ p : ZMod Nx × ZMod Ny, rhs p :=
  sum_uniform_mul_eq_of_solve Nx Ny dx dy imex233Gamma dt ε hstage

end HighOrderIMEX

/-! ### 4. Section 2.3: Nonlinear Conservation–Diffusion–Reaction Extension -/

section NonlinearExtension

private lemma continuous_partial_x_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun x ↦ g (x, q.2)) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun x ↦ g (x, q.2)) q.1) =
      fun q ↦ (fderiv ℝ g q) (1, 0) := funext fun q ↦ by
    have hin : HasDerivAt (fun x : ℝ ↦ (x, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (((hg.differentiable one_ne_zero q).hasFDerivAt).comp_hasDerivAt q.1 hin).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma continuous_partial_y_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun y ↦ g (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ g (q.1, y)) q.2) =
      fun q ↦ (fderiv ℝ g q) (0, 1) := funext fun q ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ (q.1, y)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    exact (((hg.differentiable one_ne_zero q).hasFDerivAt).comp_hasDerivAt q.2 hin).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma continuous_time_deriv_c1 {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t₀ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (u q) t₀) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (u q) t₀) =
      fun q ↦ (fderiv ℝ (Function.uncurry u) (q, t₀)) ((0, 0), 1) := funext fun q ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (q, s)) ((0, 0), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ q).prodMk (hasDerivAt_id' t₀)
    exact (((hu.differentiable one_ne_zero (q, t₀)).hasFDerivAt).comp_hasDerivAt t₀ hp).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 0), 1)).continuous.comp
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))

private lemma intervalIntegral_sub_edge_nonlinear {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V)
    {u₀ : ℝ × ℝ → ℝ} (hu₀ : Continuous u₀)
    {αs βs : ℝ → ℝ} (hαs : Continuous αs) (hβs : Continuous βs)
    {w₀ : ℝ × ℝ → ℝ × ℝ} (hw : ∀ s ∈ Set.Icc a b, w₀ (γ s) = (αs s, βs s)) :
    (∫ s in a..b,
      (((V (γ s)).1 - (w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((V (γ s)).2 - (w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) =
    (∫ s in a..b,
      ((V (γ s)).1 * deriv (fun r ↦ (γ r).2) s - (V (γ s)).2 * deriv (fun r ↦ (γ r).1) s)) -
    (∫ s in a..b,
      (((w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have h1 : ContDiff ℝ (0 + 1) (fun r ↦ (γ r).1) := contDiff_fst.comp hγ
  have h2 : ContDiff ℝ (0 + 1) (fun r ↦ (γ r).2) := contDiff_snd.comp hγ
  have hcV : Continuous (fun s ↦
      (V (γ s)).1 * deriv (fun r ↦ (γ r).2) s - (V (γ s)).2 * deriv (fun r ↦ (γ r).1) s) :=
    (((continuous_fst.comp (hV.comp hγ.continuous)).mul h2.deriv'.continuous).sub
      ((continuous_snd.comp (hV.comp hγ.continuous)).mul h1.deriv'.continuous))
  have hcw : Continuous (fun s ↦
      (αs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        (βs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s) :=
    (((hαs.mul (hu₀.comp hγ.continuous)).mul h2.deriv'.continuous).sub
      ((hβs.mul (hu₀.comp hγ.continuous)).mul h1.deriv'.continuous))
  have hrew : (∫ s in a..b,
      (((w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) =
      ∫ s in a..b,
        ((αs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
          (βs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [huIcc] at hs; rw [hw s hs]
  rw [hrew, ← intervalIntegral.integral_sub (hcV.intervalIntegrable a b)
    (hcw.intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [huIcc] at hs; rw [hw s hs]; dsimp only; ring

private lemma nonlinear_pde_rhs_eq
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (t₁ t₀ ε : ℝ)
    (hinj₀ : Set.InjOn (bilinearDeformMap α β (t₀ - t₁)) (rectSet xL xR yB yT))
    (hJ₀ : ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t₀ - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {f₁ f₂ r : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hr : Continuous r)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2) + r (u q t₀)) :
    (∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, deriv (u q) t₀) +
      quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
        (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)) =
      -quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ (f₁ (u q t₀) - (w q t₀).1 * u q t₀, f₂ (u q t₀) - (w q t₀).2 * u q t₀)) +
        ε * (∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) +
        ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, r (u q t₀) := by
  set Ψ := bilinearDeformMap α β (t₀ - t₁)
  set R := rectSet xL xR yB yT
  set Ω := Ψ '' R
  have hΨ : ContDiff ℝ 1 Ψ := hα.contDiff_bilinearDeformMap hβ (t₀ - t₁)
  have hΩ_comp : IsCompact Ω := (isCompact_rectSet xL xR yB yT).image hΨ.continuous
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hu0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) := hu.comp (contDiff_id.prodMk contDiff_const)
  set V : ℝ × ℝ → ℝ × ℝ := fun q ↦ (f₁ (u q t₀), f₂ (u q t₀))
  have hV : ContDiff ℝ 1 V := (hf₁.comp hu0).prodMk (hf₂.comp hu0)
  have hut_int : IntegrableOn (fun q ↦ deriv (u q) t₀) Ω volume :=
    (continuous_time_deriv_c1 hu t₀).continuousOn.integrableOn_compact hΩ_comp
  set divV : ℝ × ℝ → ℝ := fun q ↦
    deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 + deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2
  have hdiv_cont : Continuous divV :=
    (continuous_partial_x_c1 (hf₁.comp hu0)).add (continuous_partial_y_c1 (hf₂.comp hu0))
  have hdiv_int : IntegrableOn divV Ω volume :=
    hdiv_cont.continuousOn.integrableOn_compact hΩ_comp
  have hr_int : IntegrableOn (fun q ↦ r (u q t₀)) Ω volume :=
    (hr.comp hu0.continuous).continuousOn.integrableOn_compact hΩ_comp
  set lapU : ℝ × ℝ → ℝ := fun q ↦
    deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 + deriv (deriv fun y ↦ u (q.1, y) t₀) q.2
  have hεlap_int : IntegrableOn (fun q ↦ ε * lapU q) Ω volume :=
    ((hut_int.add hdiv_int).sub hr_int).congr_fun
      (fun q hq ↦ show deriv (u q) t₀ + divV q - r (u q t₀) = ε * lapU q by
        dsimp only [divV, lapU]; linarith [hpde q hq]) hΩ_meas
  have hsum_int : IntegrableOn (fun q ↦ ε * lapU q + r (u q t₀)) Ω volume :=
    hεlap_int.add hr_int
  have hdt_eq : (∫ q in Ω, deriv (u q) t₀) =
      (ε * (∫ q in Ω, lapU q) + ∫ q in Ω, r (u q t₀)) - quadBoundaryFlux xL xR yB yT Ψ V := by
    rw [setIntegral_congr_fun hΩ_meas fun q hq ↦
        show deriv (u q) t₀ = (ε * lapU q + r (u q t₀)) - divV q by
          dsimp only [divV, lapU]; linarith [hpde q hq],
      integral_sub hsum_int hdiv_int, integral_add hεlap_int hr_int,
      integral_const_mul,
      show divV = fun q ↦ deriv (fun x ↦ (V (x, q.2)).1) q.1 +
        deriv (fun y ↦ (V (q.1, y)).2) q.2 from rfl,
      integral_div_bilinearDeformMap_eq_quadBoundaryFlux hx hy hα hβ hinj₀ hJ₀ hV]
  rw [hdt_eq]
  have hbB := intervalIntegral_sub_edge_nonlinear hx (hΨ.comp (by fun_prop)) hV.continuous
    hu0.continuous (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun ξ hξ ↦ hw (ξ, yB) (mem_rectSet_iff.mpr ⟨hξ, ⟨le_rfl, hy⟩⟩)) (w₀ := fun q ↦ w q t₀)
  have hbR := intervalIntegral_sub_edge_nonlinear hy (hΨ.comp (by fun_prop)) hV.continuous
    hu0.continuous (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun η hη ↦ hw (xR, η) (mem_rectSet_iff.mpr ⟨⟨hx, le_rfl⟩, hη⟩)) (w₀ := fun q ↦ w q t₀)
  have hbT := intervalIntegral_sub_edge_nonlinear hx (hΨ.comp (by fun_prop)) hV.continuous
    hu0.continuous (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun ξ hξ ↦ hw (ξ, yT) (mem_rectSet_iff.mpr ⟨hξ, ⟨hy, le_rfl⟩⟩)) (w₀ := fun q ↦ w q t₀)
  have hbL := intervalIntegral_sub_edge_nonlinear hy (hΨ.comp (by fun_prop)) hV.continuous
    hu0.continuous (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun η hη ↦ hw (xL, η) (mem_rectSet_iff.mpr ⟨⟨le_rfl, hx⟩, hη⟩)) (w₀ := fun q ↦ w q t₀)
  simp only [quadBoundaryFlux_eq_sum_integrals]
  dsimp only [Function.comp_apply, V, lapU] at hbB hbR hbT hbL ⊢
  rw [hbB, hbR, hbT, hbL]; ring

/-- **Nonlinear Scalar Conservation–Diffusion–Reaction Moving-Cell Identity (`HasDerivWithinAt`)**:
for any `C^1` solution `u` of `∂_t u + ∂_x(f_1(u)) + ∂_y(f_2(u)) = ε Δ u + r(u)`
(`\label{eq:convec_diffu_reac_nonlinear}` with reaction term `r(u)`), the within-`J` time derivative
of the moving-cell integral `∫_{Ĩ_{i,j}(t)} u` equals the modified-characteristic flux integral
`-∫_{∂Ĩ} (f_1(u) - α u, f_2(u) - β u) · n ds` plus `ε ∫_{Ĩ} Δ u + ∫_{Ĩ} r(u)`. -/
theorem hasDerivWithinAt_nonlinearELFV_integral
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ} {J : Set ℝ} (ht₀ : t₀ ∈ J)
    (hinj : ∀ t ∈ J, Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT))
    (hJ : ∀ t ∈ J, ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {f₁ f₂ r : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hr : Continuous r)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2) + r (u q t₀)) :
    HasDerivWithinAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ (f₁ (u q t₀) - (w q t₀).1 * u q t₀, f₂ (u q t₀) - (w q t₀).2 * u q t₀)) +
        ε * (∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) +
        ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, r (u q t₀))
      J t₀ :=
  (hasDerivWithinAt_integral_bilinearDeformMap hx hy hα hβ ht₀ hinj hJ hu hw).congr_deriv
    (nonlinear_pde_rhs_eq hx hy hα hβ t₁ t₀ ε (hinj t₀ ht₀) (hJ t₀ ht₀)
      hu hf₁ hf₂ hr hw hpde)

/-- **Nonlinear Scalar Conservation–Diffusion–Reaction Moving-Cell Identity (`HasDerivAt`)**:
two-sided derivative counterpart under local `𝓝 t₀` admissibility (specializing at `r = 0` to
`hasDerivAt_integral_nonlinearConsDiff_bilinearDeformMap`). -/
theorem hasDerivAt_nonlinearELFV_integral
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {f₁ f₂ r : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hr : Continuous r)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2) + r (u q t₀)) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ (f₁ (u q t₀) - (w q t₀).1 * u q t₀, f₂ (u q t₀) - (w q t₀).2 * u q t₀)) +
        ε * (∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) +
        ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, r (u q t₀))
      t₀ := by
  obtain ⟨hinj₀, hJ₀⟩ := hadm.self_of_nhds
  exact (hasDerivAt_integral_bilinearDeformMap hx hy hα hβ hadm hu hw).congr_deriv
    (nonlinear_pde_rhs_eq hx hy hα hβ t₁ t₀ ε hinj₀ hJ₀ hu hf₁ hf₂ hr hw hpde)

/-- Modification 1 Rankine–Hugoniot wave speed: `(f uR - f uL) / (uR - uL)` for `uL ≠ uR` and
the characteristic speed `deriv f uL` on the smooth diagonal `uL = uR`. -/
noncomputable def rankineHugoniotSpeed (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uL = uR then deriv f uL else (f uR - f uL) / (uR - uL)

theorem rankineHugoniotSpeed_def (f : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f uL uR =
      if uL = uR then deriv f uL else (f uR - f uL) / (uR - uL) :=
  rfl

/-- On equal states `uL = uR`, `rankineHugoniotSpeed` reduces identically to `f'(u)` as in
`\label{eq:alpha_beta_tnp1_2}` (`method.tex`, lines 538–541). -/
@[simp, grind =]
theorem rankineHugoniotSpeed_diag (f : ℝ → ℝ) (u : ℝ) :
    rankineHugoniotSpeed f u u = deriv f u := by
  simp [rankineHugoniotSpeed_def]

/-- Symmetry `rankineHugoniotSpeed f uL uR = rankineHugoniotSpeed f uR uL` ensuring a single-valued
interface wave speed across shared cell edges and corners. -/
theorem rankineHugoniotSpeed_symm (f : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f uL uR = rankineHugoniotSpeed f uR uL := by
  by_cases h : uL = uR
  · subst h; rfl
  · have h' : uR ≠ uL := Ne.symm h
    simp only [rankineHugoniotSpeed_def, h, h', ↓reduceIte]
    have hden : uL - uR ≠ 0 := sub_ne_zero.mpr h
    have hden' : uR - uL ≠ 0 := sub_ne_zero.mpr h'
    field_simp [hden, hden']; ring

/-- Exact Rankine–Hugoniot jump identity `f uR - f uL = rankineHugoniotSpeed f uL uR * (uR - uL)`
for all `uL, uR : ℝ` (without any `uL ≠ uR` side condition). -/
theorem rankineHugoniotSpeed_mul_sub (f : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f uL uR * (uR - uL) = f uR - f uL := by
  by_cases h : uL = uR
  · subst h; simp
  · simp only [rankineHugoniotSpeed_def, h, ↓reduceIte]
    exact div_mul_cancel₀ (f uR - f uL) (sub_ne_zero.mpr (Ne.symm h))

/-- Limit consistency: as `uR → uL`, `rankineHugoniotSpeed f uL uR` converges to `deriv f uL`
whenever `f` is differentiable at `uL`. -/
theorem tendsto_rankineHugoniotSpeed_diag {f : ℝ → ℝ} {uL : ℝ} (hf : DifferentiableAt ℝ f uL) :
    Tendsto (fun uR ↦ rankineHugoniotSpeed f uL uR) (𝓝 uL) (𝓝 (deriv f uL)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ, hδ, hclose⟩ := hslope ε hε
  filter_upwards [Metric.ball_mem_nhds uL hδ] with uR huR
  by_cases heq : uL = uR
  · subst heq; simp [hε]
  · have hne : uR ∈ ({uL}ᶜ : Set ℝ) := Ne.symm heq
    have hsp := hclose hne huR
    rw [slope_def_field] at hsp
    rwa [show rankineHugoniotSpeed f uL uR = (f uR - f uL) / (uR - uL) by
      simp [rankineHugoniotSpeed_def, heq]]

/-- Corner characteristic velocity `(α_{i+1/2,j+1/2}, β_{i+1/2,j+1/2})` at a cell vertex obtained by
averaging the adjacent interface Rankine–Hugoniot speeds across the four meeting cell states
`(uLB, uRB, uLT, uRT)`, reducing to `(f_1'(u), f_2'(u))` when the four corner traces agree. -/
noncomputable def nonlinearCornerVel (f₁ f₂ : ℝ → ℝ) (uLB uRB uLT uRT : ℝ) : ℝ × ℝ :=
  ((rankineHugoniotSpeed f₁ uLB uRB + rankineHugoniotSpeed f₁ uLT uRT) / 2,
   (rankineHugoniotSpeed f₂ uLB uLT + rankineHugoniotSpeed f₂ uRB uRT) / 2)

theorem nonlinearCornerVel_def (f₁ f₂ : ℝ → ℝ) (uLB uRB uLT uRT : ℝ) :
    nonlinearCornerVel f₁ f₂ uLB uRB uLT uRT =
      ((rankineHugoniotSpeed f₁ uLB uRB + rankineHugoniotSpeed f₁ uLT uRT) / 2,
       (rankineHugoniotSpeed f₂ uLB uLT + rankineHugoniotSpeed f₂ uRB uRT) / 2) :=
  rfl

/-- When a single continuous/single-valued WENO trace `u = W(Ū^n)(x_{i±1/2}, y_{j±1/2})` is
evaluated at the vertex, `nonlinearCornerVel` equals `(f_1'(u), f_2'(u))`. -/
@[simp, grind =]
theorem nonlinearCornerVel_const (f₁ f₂ : ℝ → ℝ) (u : ℝ) :
    nonlinearCornerVel f₁ f₂ u u u u = (deriv f₁ u, deriv f₂ u) := by
  ext <;> simp [nonlinearCornerVel_def]

/-- Modification 1 $Q^1(I_{i,j})$ bilinear modified velocity field `(α, β)` on cell
`[xL, xR] × [yB, yT]` interpolating nodal characteristic speeds at the four cell corners
(`\label{eq:alpha_beta_tnp1_2}`, `method.tex`, lines 536–543). -/
noncomputable def nonlinearModifiedVelocity (xL xR yB yT : ℝ)
    (vLB vRB vLT vRT : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (q1CornerInterp xL xR yB yT vLB.1 vRB.1 vLT.1 vRT.1 p,
   q1CornerInterp xL xR yB yT vLB.2 vRB.2 vLT.2 vRT.2 p)

theorem nonlinearModifiedVelocity_def (xL xR yB yT : ℝ)
    (vLB vRB vLT vRT : ℝ × ℝ) (p : ℝ × ℝ) :
    nonlinearModifiedVelocity xL xR yB yT vLB vRB vLT vRT p =
      (q1CornerInterp xL xR yB yT vLB.1 vRB.1 vLT.1 vRT.1 p,
       q1CornerInterp xL xR yB yT vLB.2 vRB.2 vLT.2 vRT.2 p) :=
  rfl

/-- Both components of `nonlinearModifiedVelocity` belong to $Q^1(\mathbb{R}^2)$
(`IsBilinearFunction`), enabling direct instantiation of `bilinearDeformMap`. -/
theorem isBilinearFunction_nonlinearModifiedVelocity (xL xR yB yT : ℝ)
    (vLB vRB vLT vRT : ℝ × ℝ) :
    IsBilinearFunction (fun p ↦ (nonlinearModifiedVelocity xL xR yB yT vLB vRB vLT vRT p).1) ∧
      IsBilinearFunction (fun p ↦ (nonlinearModifiedVelocity xL xR yB yT vLB vRB vLT vRT p).2) :=
  ⟨isBilinearFunction_q1CornerInterp xL xR yB yT vLB.1 vRB.1 vLT.1 vRT.1,
   isBilinearFunction_q1CornerInterp xL xR yB yT vLB.2 vRB.2 vLT.2 vRT.2⟩

/-- Modification 2 (`method.tex`, lines 545–548): recovery of the intermediate-stage velocity field
`(f_1'(W(Ū^{(k)})(q)), f_2'(W(Ū^{(k)})(q)))` at `t ∈ (t^n, t^{n+1}]` from the predicted WENO
stage reconstruction `uStageRecon : ℝ × ℝ → ℝ` (e.g. `Ū^{(1)}` at `t^{n+1/2}` in
`\label{eq:scheme_IMEX122_2}`). -/
noncomputable def predictedStageFluxVel (f₁ f₂ : ℝ → ℝ) (uStageRecon : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ × ℝ :=
  (deriv f₁ (uStageRecon q), deriv f₂ (uStageRecon q))

theorem predictedStageFluxVel_def (f₁ f₂ : ℝ → ℝ) (uStageRecon : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    predictedStageFluxVel f₁ f₂ uStageRecon q =
      (deriv f₁ (uStageRecon q), deriv f₂ (uStageRecon q)) :=
  rfl

/-- For linear advection fluxes `f₁(u) = a₀ * u`, `f₂(u) = b₀ * u`, `predictedStageFluxVel`
recovers the exact velocity `(a₀, b₀)` independent of the predicted stage state. -/
theorem predictedStageFluxVel_linear (a₀ b₀ : ℝ) (uStageRecon : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    predictedStageFluxVel (fun u ↦ a₀ * u) (fun u ↦ b₀ * u) uStageRecon q = (a₀, b₀) := by
  rw [predictedStageFluxVel_def]
  have h1 : deriv (fun u : ℝ ↦ a₀ * u) (uStageRecon q) = a₀ := by simp
  have h2 : deriv (fun u : ℝ ↦ b₀ * u) (uStageRecon q) = b₀ := by simp
  rw [h1, h2]

/-- **Pure Lagrangian Exact Mass Conservation for Nonlinear Conservation Laws**: when `ε = 0`,
reaction vanishes (`r ≡ 0`), and the modified characteristic velocity satisfies the secant
Lagrangian condition `w(q, t₀) * u(q, t₀) = (f_1(u(q, t₀)), f_2(u(q, t₀)))` (equivalently
`(α, β) = (f_1(u) / u, f_2(u) / u)` wherever `u ≠ 0`), the time derivative of the moving-cell mass
`∫_{Ĩ_{i,j}(t)} u` vanishes identically. -/
theorem hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hsecant : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      (w q t₀).1 * u q t₀ = f₁ (u q t₀) ∧ (w q t₀).2 * u q t₀ = f₂ (u q t₀))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2 = 0) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      0 t₀ := by
  have hd := hasDerivAt_nonlinearELFV_integral hx hy hα hβ (ε := 0) hadm hu hf₁ hf₂
    (r := fun _ ↦ 0) continuous_const hw
    (fun q hq ↦ by rw [hpde q hq, zero_mul, add_zero])
  refine hd.congr_deriv ?_
  simp only [zero_mul, integral_zero, add_zero, neg_eq_zero]
  set Ψ := bilinearDeformMap α β (t₀ - t₁)
  set Vdiff : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (f₁ (u q t₀) - (w q t₀).1 * u q t₀, f₂ (u q t₀) - (w q t₀).2 * u q t₀)
  have hV0 : ∀ p ∈ rectSet xL xR yB yT, Vdiff (Ψ p) = (0, 0) := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := hsecant (Ψ p) ⟨p, hp, rfl⟩
    exact Prod.ext (sub_eq_zero.mpr h1.symm) (sub_eq_zero.mpr h2.symm)
  have huX : Set.uIcc xL xR = Set.Icc xL xR := Set.uIcc_of_le hx
  have huY : Set.uIcc yB yT = Set.Icc yB yT := Set.uIcc_of_le hy
  rw [quadBoundaryFlux_eq_sum_integrals]
  have hB : (∫ ξ in xL..xR,
      ((Vdiff (Ψ (ξ, yB))).1 * deriv (fun s ↦ (Ψ (s, yB)).2) ξ -
        (Vdiff (Ψ (ξ, yB))).2 * deriv (fun s ↦ (Ψ (s, yB)).1) ξ)) = 0 := by
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [huX] at hξ
    rw [hV0 (ξ, yB) (mem_rectSet_iff.mpr ⟨hξ, ⟨le_rfl, hy⟩⟩)]; simp
  have hR : (∫ η in yB..yT,
      ((Vdiff (Ψ (xR, η))).1 * deriv (fun s ↦ (Ψ (xR, s)).2) η -
        (Vdiff (Ψ (xR, η))).2 * deriv (fun s ↦ (Ψ (xR, s)).1) η)) = 0 := by
    refine (intervalIntegral.integral_congr fun η hη ↦ ?_).trans intervalIntegral.integral_zero
    rw [huY] at hη
    rw [hV0 (xR, η) (mem_rectSet_iff.mpr ⟨⟨hx, le_rfl⟩, hη⟩)]; simp
  have hT : (∫ ξ in xL..xR,
      ((Vdiff (Ψ (ξ, yT))).1 * deriv (fun s ↦ (Ψ (s, yT)).2) ξ -
        (Vdiff (Ψ (ξ, yT))).2 * deriv (fun s ↦ (Ψ (s, yT)).1) ξ)) = 0 := by
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [huX] at hξ
    rw [hV0 (ξ, yT) (mem_rectSet_iff.mpr ⟨hξ, ⟨hy, le_rfl⟩⟩)]; simp
  have hL : (∫ η in yB..yT,
      ((Vdiff (Ψ (xL, η))).1 * deriv (fun s ↦ (Ψ (xL, s)).2) η -
        (Vdiff (Ψ (xL, η))).2 * deriv (fun s ↦ (Ψ (xL, s)).1) η)) = 0 := by
    refine (intervalIntegral.integral_congr fun η hη ↦ ?_).trans intervalIntegral.integral_zero
    rw [huY] at hη
    rw [hV0 (xL, η) (mem_rectSet_iff.mpr ⟨⟨le_rfl, hx⟩, hη⟩)]; simp
  change (∫ ξ in xL..xR,
      ((Vdiff (Ψ (ξ, yB))).1 * deriv (fun s ↦ (Ψ (s, yB)).2) ξ -
        (Vdiff (Ψ (ξ, yB))).2 * deriv (fun s ↦ (Ψ (s, yB)).1) ξ)) +
    (∫ η in yB..yT,
      ((Vdiff (Ψ (xR, η))).1 * deriv (fun s ↦ (Ψ (xR, s)).2) η -
        (Vdiff (Ψ (xR, η))).2 * deriv (fun s ↦ (Ψ (xR, s)).1) η)) -
    (∫ ξ in xL..xR,
      ((Vdiff (Ψ (ξ, yT))).1 * deriv (fun s ↦ (Ψ (s, yT)).2) ξ -
        (Vdiff (Ψ (ξ, yT))).2 * deriv (fun s ↦ (Ψ (s, yT)).1) ξ)) -
    (∫ η in yB..yT,
      ((Vdiff (Ψ (xL, η))).1 * deriv (fun s ↦ (Ψ (xL, s)).2) η -
        (Vdiff (Ψ (xL, η))).2 * deriv (fun s ↦ (Ψ (xL, s)).1) η)) = 0
  rw [hB, hR, hT, hL]; ring

/-- Specialization of `hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero` to nowhere-vanishing states
`u(q, t₀) ≠ 0` with explicit ratio velocity `(w₁, w₂) = (f_1(u) / u, f_2(u) / u)`. -/
theorem hasDerivAt_nonlinearELFV_div_velocity_eq_zero
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hu_ne : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, u q t₀ ≠ 0)
    (hw_div : ∀ p ∈ rectSet xL xR yB yT,
      let q := bilinearDeformMap α β (t₀ - t₁) p
      (f₁ (u q t₀) / u q t₀, f₂ (u q t₀) / u q t₀) = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ f₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ f₂ (u (q.1, y) t₀)) q.2 = 0) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      0 t₀ :=
  hasDerivAt_nonlinearELFV_pure_lagrangian_eq_zero hx hy hα hβ hadm hu hf₁ hf₂
    (w := fun q s ↦ (f₁ (u q s) / u q s, f₂ (u q s) / u q s)) hw_div
    (fun q hq ↦ ⟨div_mul_cancel₀ _ (hu_ne q hq), div_mul_cancel₀ _ (hu_ne q hq)⟩) hpde

end NonlinearExtension

end Papers.arxiv_2406_01479
