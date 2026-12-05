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
public import Papers.arxiv_2406_01479.TimeTableaus

/-!
# Modified Characteristics and Eulerian–Lagrangian Finite-Volume Formulation

Formalization of Section 2.1 and Remark 2.1 of Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, and
Jianxian Qiu,
*Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear convection-diffusion
equations* (`arXiv:2406.01479v1`, `method.tex`):

1. **Eulerian finite-volume cells (`elCellRect`, `elCellAvg`) and nodal $Q^1$ modified velocities
   (`modifiedVelX`, `modifiedVelY`, Eq. `\label{eq:alpha_beta_tnp1}`)**: bilinear interpolation of
   nodal values of $(a(\cdot, t^{n+1}), b(\cdot, t^{n+1}))$ at the four corners of
   $I_{i,j} = [x_L, x_R] \times [y_B, y_T]$, bilinearity, exact corner reproduction, uniqueness in
   $Q^1(I_{i,j})$, conforming inter-element continuity across shared vertical and horizontal cell
   interfaces, and anisotropic $O(\Delta x^2 + \Delta y^2)$ $C^2$ approximation bounds.
2. **Straight-line modified characteristics (`modifiedCharMap`, Eq.
   `\label{eq:modified_characteristics}`), dynamic upstream regions (`dynamicCellImage`, Eq.
   `\label{eq:dynamic_region}`), and constant characteristic velocity (`hasDerivAt_modifiedCharMap`,
   Eq. `\label{eq:modified_velocity}`)**: terminal cell recovery at $t = t^{n+1}$, inter-element
   interface compatibility of dynamic cells, and constant velocity along straight characteristic
   rays.
3. **Eulerian–Lagrangian finite-volume moving-cell balance law (`hasDerivWithinAt_elFV_integral`,
   `hasDerivAt_elFV_integral`, Eqs. `\label{EL_FV_formulation_derivation}`–
   `\label{EL_FV_formulation}`)**: Reynolds transport balance on $\widetilde{I}_{i,j}(t)$,
   adjacent-cell convective boundary flux cancellation (`elFV_shared_vertical_edge_flux_cancel`,
   `elFV_shared_horizontal_edge_flux_cancel`, `elFV_flux_add_horizontal_adj`,
   `elFV_flux_add_vertical_adj`), and pure Lagrangian mass conservation
   (`hasDerivAt_elFV_lagrangian_eq_zero`).
4. **Empirical time-step constraints and quadrilateral non-degeneracy (Remark 2.1, Eqs.
   `\label{eq:empirical_time_step_estimate_1}`–`\label{eq:time_constraint_es}`)**: Jacobian
   positivity step `empiricalTimeStep1`, residual convective CFL step `empiricalTimeStep2`,
   bilinear velocity approximation step `empiricalTimeStep3` with
   $\Delta t \sim \sqrt{\min\{\Delta x, \Delta y\}}$ scaling, combined step
   `admissibleELTimeStep`, exact four-corner triangle area positivity equivalence
   (`elCell_quadCornerAreas_pos_iff_jacobianDet_pos`), and backward-step Jacobian expansion
   (`elCell_bilinearJacobianDet_backward_eq`).

## Main declarations

- Cell geometry & $Q^1$ modified velocities: `Papers.arxiv_2406_01479.elCellRect`,
  `Papers.arxiv_2406_01479.elCellAvg`, `Papers.arxiv_2406_01479.modifiedVelX`,
  `Papers.arxiv_2406_01479.modifiedVelY`,
  `Papers.arxiv_2406_01479.isBilinearFunction_modifiedVelX`,
  `Papers.arxiv_2406_01479.isBilinearFunction_modifiedVelY`,
  `Papers.arxiv_2406_01479.modifiedVelX_shared_vertical_edge`,
  `Papers.arxiv_2406_01479.modifiedVelY_shared_vertical_edge`,
  `Papers.arxiv_2406_01479.modifiedVelX_shared_horizontal_edge`,
  `Papers.arxiv_2406_01479.modifiedVelY_shared_horizontal_edge`,
  `Papers.arxiv_2406_01479.abs_sub_modifiedVelX_le`,
  `Papers.arxiv_2406_01479.abs_sub_modifiedVelY_le`.
- Modified characteristics & dynamic upstream cells:
  `Papers.arxiv_2406_01479.modifiedCharMap`, `Papers.arxiv_2406_01479.dynamicCellImage`,
  `Papers.arxiv_2406_01479.dynamicCellImage_self`,
  `Papers.arxiv_2406_01479.hasDerivAt_modifiedCharMap`.
- Eulerian–Lagrangian finite-volume balance & conservation:
  `Papers.arxiv_2406_01479.elConvectiveFluxField`,
  `Papers.arxiv_2406_01479.elFVConvectiveRHS`,
  `Papers.arxiv_2406_01479.elFVDiffusiveRHS`,
  `Papers.arxiv_2406_01479.hasDerivWithinAt_elFV_integral`,
  `Papers.arxiv_2406_01479.hasDerivAt_elFV_integral`,
  `Papers.arxiv_2406_01479.elFV_shared_vertical_edge_flux_cancel`,
  `Papers.arxiv_2406_01479.elFV_shared_horizontal_edge_flux_cancel`,
  `Papers.arxiv_2406_01479.elFV_flux_add_horizontal_adj`,
  `Papers.arxiv_2406_01479.elFV_flux_add_vertical_adj`,
  `Papers.arxiv_2406_01479.hasDerivAt_elFV_lagrangian_eq_zero`.
- Remark 2.1 time-step bounds & corner-area non-degeneracy:
  `Papers.arxiv_2406_01479.empiricalTimeStep1`,
  `Papers.arxiv_2406_01479.empiricalTimeStep2`,
  `Papers.arxiv_2406_01479.q1InterpErrorBound`,
  `Papers.arxiv_2406_01479.empiricalTimeStep3`,
  `Papers.arxiv_2406_01479.admissibleELTimeStep`,
  `Papers.arxiv_2406_01479.elCell_quadCornerAreas_pos_iff_jacobianDet_pos`,
  `Papers.arxiv_2406_01479.elCell_bilinearJacobianDet_backward_eq`.

## Source correspondence

- `method.tex` (lines 6–144, Section 2.1
  `\label{sec:first_order_EL_scheme}`):
  - Cell partition $I_{i,j}$ and cell averages $\overline{u}_{i,j}^n$ (lines 11–15):
    `elCellRect`, `elCellAvg`.
  - Eq. `\label{eq:alpha_beta_tnp1}` (lines 19–25): `modifiedVelX`, `modifiedVelY`,
    `isBilinearFunction_modifiedVelX`, `isBilinearFunction_modifiedVelY`,
    `modifiedVelX_shared_vertical_edge`, `modifiedVelY_shared_vertical_edge`,
    `modifiedVelX_shared_horizontal_edge`, `modifiedVelY_shared_horizontal_edge`.
  - Eqs. `\label{eq:dynamic_region}`,
    `\label{eq:modified_velocity}` (lines 26–45): `modifiedCharMap`, `dynamicCellImage`,
    `dynamicCellImage_self`, `hasDerivAt_modifiedCharMap`.
  - Eqs. `\label{EL_FV_formulation_derivation}`, `\label{EL_FV_formulation}` (lines 62–79):
    `elConvectiveFluxField`, `elFVConvectiveRHS`, `elFVDiffusiveRHS`,
    `hasDerivWithinAt_elFV_integral`, `hasDerivAt_elFV_integral`,
    `elFV_shared_vertical_edge_flux_cancel`, `elFV_shared_horizontal_edge_flux_cancel`,
    `elFV_flux_add_horizontal_adj`, `elFV_flux_add_vertical_adj`,
    `hasDerivAt_elFV_lagrangian_eq_zero`.
  - Remark 2.1 (`\label{rem:time_step_constraint}`, Eqs.
    `\label{eq:empirical_time_step_estimate_1}`, lines 121–144):
    `empiricalTimeStep1`, `empiricalTimeStep2`, `q1InterpErrorBound`, `empiricalTimeStep3`,
    `admissibleELTimeStep`, `elCell_quadCornerAreas_pos_iff_jacobianDet_pos`,
    `elCell_bilinearJacobianDet_backward_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

open MeasureTheory Set NumericalAnalysis
open scoped Topology

/-! ### 1. Eulerian Cell Geometry and Nodal $Q^1$ Modified Velocity Field -/

section ModifiedVelocity

/-- Closed Eulerian finite-volume cell `I_{i,j} = [xL, xR] × [yB, yT]`. -/
def elCellRect (xL xR yB yT : ℝ) : Set (ℝ × ℝ) :=
  rectSet xL xR yB yT

theorem elCellRect_def (xL xR yB yT : ℝ) :
    elCellRect xL xR yB yT = rectSet xL xR yB yT :=
  rfl

theorem elCellRect_area {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) :
    volume.real (elCellRect xL xR yB yT) = (xR - xL) * (yT - yB) :=
  volume_real_rectSet hx hy

theorem elCellRect_area_pos {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT) :
    0 < volume.real (elCellRect xL xR yB yT) :=
  volume_real_rectSet_pos hx hy

/-- Cell average `(1 / |I_{i,j}|) ∬_{I_{i,j}} u(x, y) dx dy` of a scalar field `u` over
`elCellRect xL xR yB yT`. -/
noncomputable def elCellAvg (xL xR yB yT : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  (1 / volume.real (elCellRect xL xR yB yT)) * ∫ q in elCellRect xL xR yB yT, u q

theorem elCellAvg_def (xL xR yB yT : ℝ) (u : ℝ × ℝ → ℝ) :
    elCellAvg xL xR yB yT u =
      (1 / volume.real (elCellRect xL xR yB yT)) * ∫ q in elCellRect xL xR yB yT, u q :=
  rfl

theorem elCellAvg_eq {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT) (u : ℝ × ℝ → ℝ) :
    elCellAvg xL xR yB yT u =
      (1 / ((xR - xL) * (yT - yB))) * ∫ q in rectSet xL xR yB yT, u q := by
  rw [elCellAvg_def, elCellRect_area hx hy, elCellRect_def]

/-- First component `α(x, y, t^{n+1}) ∈ Q^1(I_{i,j})` of the modified velocity field defined by
nodal $Q^1$ corner interpolation of `a(·, t^{n+1})` on `rectSet xL xR yB yT`
(Eq. `\label{eq:alpha_beta_tnp1}`). -/
noncomputable def modifiedVelX
    (a : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) (p : ℝ × ℝ) : ℝ :=
  q1CornerInterp xL xR yB yT
    (a (xL, yB) tnp1) (a (xR, yB) tnp1) (a (xL, yT) tnp1) (a (xR, yT) tnp1) p

/-- Second component `β(x, y, t^{n+1}) ∈ Q^1(I_{i,j})` of the modified velocity field defined by
nodal $Q^1$ corner interpolation of `b(·, t^{n+1})` on `rectSet xL xR yB yT`
(Eq. `\label{eq:alpha_beta_tnp1}`). -/
noncomputable def modifiedVelY
    (b : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) (p : ℝ × ℝ) : ℝ :=
  q1CornerInterp xL xR yB yT
    (b (xL, yB) tnp1) (b (xR, yB) tnp1) (b (xL, yT) tnp1) (b (xR, yT) tnp1) p

theorem modifiedVelX_def (a : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) (p : ℝ × ℝ) :
    modifiedVelX a tnp1 xL xR yB yT p =
      q1CornerInterp xL xR yB yT
        (a (xL, yB) tnp1) (a (xR, yB) tnp1) (a (xL, yT) tnp1) (a (xR, yT) tnp1) p :=
  rfl

theorem modifiedVelY_def (b : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) (p : ℝ × ℝ) :
    modifiedVelY b tnp1 xL xR yB yT p =
      q1CornerInterp xL xR yB yT
        (b (xL, yB) tnp1) (b (xR, yB) tnp1) (b (xL, yT) tnp1) (b (xR, yT) tnp1) p :=
  rfl

/-- `modifiedVelX` belongs to the planar bilinear space $Q^1(\mathbb{R}^2)$. -/
theorem isBilinearFunction_modifiedVelX (a : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) :
    IsBilinearFunction (modifiedVelX a tnp1 xL xR yB yT) :=
  isBilinearFunction_q1CornerInterp ..

/-- `modifiedVelY` belongs to the planar bilinear space $Q^1(\mathbb{R}^2)$. -/
theorem isBilinearFunction_modifiedVelY (b : ℝ × ℝ → ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) :
    IsBilinearFunction (modifiedVelY b tnp1 xL xR yB yT) :=
  isBilinearFunction_q1CornerInterp ..

@[simp, grind =]
theorem modifiedVelX_bottomLeft (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelX a tnp1 xL xR yB yT (xL, yB) = a (xL, yB) tnp1 :=
  q1CornerInterp_bottomLeft hx hy ..

@[simp, grind =]
theorem modifiedVelX_bottomRight (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelX a tnp1 xL xR yB yT (xR, yB) = a (xR, yB) tnp1 :=
  q1CornerInterp_bottomRight hx hy ..

@[simp, grind =]
theorem modifiedVelX_topLeft (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelX a tnp1 xL xR yB yT (xL, yT) = a (xL, yT) tnp1 :=
  q1CornerInterp_topLeft hx hy ..

@[simp, grind =]
theorem modifiedVelX_topRight (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelX a tnp1 xL xR yB yT (xR, yT) = a (xR, yT) tnp1 :=
  q1CornerInterp_topRight hx hy ..

@[simp, grind =]
theorem modifiedVelY_bottomLeft (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelY b tnp1 xL xR yB yT (xL, yB) = b (xL, yB) tnp1 :=
  q1CornerInterp_bottomLeft hx hy ..

@[simp, grind =]
theorem modifiedVelY_bottomRight (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelY b tnp1 xL xR yB yT (xR, yB) = b (xR, yB) tnp1 :=
  q1CornerInterp_bottomRight hx hy ..

@[simp, grind =]
theorem modifiedVelY_topLeft (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelY b tnp1 xL xR yB yT (xL, yT) = b (xL, yT) tnp1 :=
  q1CornerInterp_topLeft hx hy ..

@[simp, grind =]
theorem modifiedVelY_topRight (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    modifiedVelY b tnp1 xL xR yB yT (xR, yT) = b (xR, yT) tnp1 :=
  q1CornerInterp_topRight hx hy ..

/-- Any bilinear function matching `a(·, tnp1)` at the four corners of `rectSet xL xR yB yT`
coincides identically with `modifiedVelX`. -/
theorem eq_modifiedVelX_of_isBilinear {a : ℝ × ℝ → ℝ → ℝ} {tnp1 xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) {α : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α)
    (hLB : α (xL, yB) = a (xL, yB) tnp1) (hRB : α (xR, yB) = a (xR, yB) tnp1)
    (hLT : α (xL, yT) = a (xL, yT) tnp1) (hRT : α (xR, yT) = a (xR, yT) tnp1) :
    α = modifiedVelX a tnp1 xL xR yB yT :=
  hα.eq_of_eq_on_corners hx hy (isBilinearFunction_modifiedVelX a tnp1 xL xR yB yT)
    (hLB.trans (modifiedVelX_bottomLeft a tnp1 hx hy).symm)
    (hRB.trans (modifiedVelX_bottomRight a tnp1 hx hy).symm)
    (hLT.trans (modifiedVelX_topLeft a tnp1 hx hy).symm)
    (hRT.trans (modifiedVelX_topRight a tnp1 hx hy).symm)

/-- Any bilinear function matching `b(·, tnp1)` at the four corners of `rectSet xL xR yB yT`
coincides identically with `modifiedVelY`. -/
theorem eq_modifiedVelY_of_isBilinear {b : ℝ × ℝ → ℝ → ℝ} {tnp1 xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) {β : ℝ × ℝ → ℝ} (hβ : IsBilinearFunction β)
    (hLB : β (xL, yB) = b (xL, yB) tnp1) (hRB : β (xR, yB) = b (xR, yB) tnp1)
    (hLT : β (xL, yT) = b (xL, yT) tnp1) (hRT : β (xR, yT) = b (xR, yT) tnp1) :
    β = modifiedVelY b tnp1 xL xR yB yT :=
  hβ.eq_of_eq_on_corners hx hy (isBilinearFunction_modifiedVelY b tnp1 xL xR yB yT)
    (hLB.trans (modifiedVelY_bottomLeft b tnp1 hx hy).symm)
    (hRB.trans (modifiedVelY_bottomRight b tnp1 hx hy).symm)
    (hLT.trans (modifiedVelY_topLeft b tnp1 hx hy).symm)
    (hRT.trans (modifiedVelY_topRight b tnp1 hx hy).symm)

/-- Inter-element continuity of `modifiedVelX` across a shared vertical cell interface `x = xM`. -/
theorem modifiedVelX_shared_vertical_edge (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ)
    {xL xM xR yB yT : ℝ} (hxL : xL < xM) (hxR : xM < xR) (hy : yB < yT) (y : ℝ) :
    modifiedVelX a tnp1 xL xM yB yT (xM, y) = modifiedVelX a tnp1 xM xR yB yT (xM, y) :=
  q1CornerInterp_shared_vertical_edge hxL hxR hy ..

/-- Inter-element continuity of `modifiedVelY` across a shared vertical cell interface `x = xM`. -/
theorem modifiedVelY_shared_vertical_edge (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ)
    {xL xM xR yB yT : ℝ} (hxL : xL < xM) (hxR : xM < xR) (hy : yB < yT) (y : ℝ) :
    modifiedVelY b tnp1 xL xM yB yT (xM, y) = modifiedVelY b tnp1 xM xR yB yT (xM, y) :=
  q1CornerInterp_shared_vertical_edge hxL hxR hy ..

/-- Inter-element continuity of `modifiedVelX` across a shared horizontal cell interface
`y = yM`. -/
theorem modifiedVelX_shared_horizontal_edge (a : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ)
    {xL xR yB yM yT : ℝ} (hx : xL < xR) (hyB : yB < yM) (hyT : yM < yT) (x : ℝ) :
    modifiedVelX a tnp1 xL xR yB yM (x, yM) = modifiedVelX a tnp1 xL xR yM yT (x, yM) :=
  q1CornerInterp_shared_horizontal_edge hx hyB hyT ..

/-- Inter-element continuity of `modifiedVelY` across a shared horizontal cell interface
`y = yM`. -/
theorem modifiedVelY_shared_horizontal_edge (b : ℝ × ℝ → ℝ → ℝ) (tnp1 : ℝ)
    {xL xR yB yM yT : ℝ} (hx : xL < xR) (hyB : yB < yM) (hyT : yM < yT) (x : ℝ) :
    modifiedVelY b tnp1 xL xR yB yM (x, yM) = modifiedVelY b tnp1 xL xR yM yT (x, yM) :=
  q1CornerInterp_shared_horizontal_edge hx hyB hyT ..

/-- Anisotropic $O(\Delta x^2 + \Delta y^2)$ $Q^1$ nodal approximation error bound for
`modifiedVelX` at `t^{n+1}` when `a(·, t^{n+1})` is $C^2$. -/
theorem abs_sub_modifiedVelX_le {xL xR yB yT Mxx Myy tnp1 : ℝ}
    (hx : xL < xR) (hy : yB < yT) {a : ℝ × ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ 2 (fun q ↦ a q tnp1))
    (hMxx : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun x ↦ a (x, q.2) tnp1) q.1| ≤ Mxx)
    (hMyy : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun y ↦ a (q.1, y) tnp1) q.2| ≤ Myy)
    {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT) :
    |a p tnp1 - modifiedVelX a tnp1 xL xR yB yT p| ≤
      (1 / 8) * Mxx * (xR - xL) ^ 2 + (1 / 8) * Myy * (yT - yB) ^ 2 :=
  abs_sub_q1CornerInterp_le hx hy ha hMxx hMyy hp

/-- Anisotropic $O(\Delta x^2 + \Delta y^2)$ $Q^1$ nodal approximation error bound for
`modifiedVelY` at `t^{n+1}` when `b(·, t^{n+1})` is $C^2$. -/
theorem abs_sub_modifiedVelY_le {xL xR yB yT Mxx Myy tnp1 : ℝ}
    (hx : xL < xR) (hy : yB < yT) {b : ℝ × ℝ → ℝ → ℝ}
    (hb : ContDiff ℝ 2 (fun q ↦ b q tnp1))
    (hMxx : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun x ↦ b (x, q.2) tnp1) q.1| ≤ Mxx)
    (hMyy : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun y ↦ b (q.1, y) tnp1) q.2| ≤ Myy)
    {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT) :
    |b p tnp1 - modifiedVelY b tnp1 xL xR yB yT p| ≤
      (1 / 8) * Mxx * (xR - xL) ^ 2 + (1 / 8) * Myy * (yT - yB) ^ 2 :=
  abs_sub_q1CornerInterp_le hx hy hb hMxx hMyy hp

end ModifiedVelocity

/-! ### 2. Straight-Line Modified Characteristics and Dynamic Upstream Regions -/

section ModifiedCharacteristics

/-- Straight-line modified characteristic curve
`(\widetilde{x}(t; (\xi, \eta, t^{n+1})), \widetilde{y}(t; (\xi, \eta, t^{n+1}))) =`
`(\xi + (t - t^{n+1}) \alpha(\xi, \eta), \eta + (t - t^{n+1}) \beta(\xi, \eta))`
passing through `p = (\xi, \eta)` at `t = t^{n+1}` (Eq. `\label{eq:modified_characteristics}`). -/
def modifiedCharMap (α β : ℝ × ℝ → ℝ) (tnp1 t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  bilinearDeformMap α β (t - tnp1) p

theorem modifiedCharMap_def (α β : ℝ × ℝ → ℝ) (tnp1 t : ℝ) (p : ℝ × ℝ) :
    modifiedCharMap α β tnp1 t p = bilinearDeformMap α β (t - tnp1) p :=
  rfl

@[simp, grind =]
theorem modifiedCharMap_fst (α β : ℝ × ℝ → ℝ) (tnp1 t : ℝ) (p : ℝ × ℝ) :
    (modifiedCharMap α β tnp1 t p).1 = p.1 + (t - tnp1) * α p :=
  rfl

@[simp, grind =]
theorem modifiedCharMap_snd (α β : ℝ × ℝ → ℝ) (tnp1 t : ℝ) (p : ℝ × ℝ) :
    (modifiedCharMap α β tnp1 t p).2 = p.2 + (t - tnp1) * β p :=
  rfl

@[simp, grind =]
theorem modifiedCharMap_self (α β : ℝ × ℝ → ℝ) (tnp1 : ℝ) (p : ℝ × ℝ) :
    modifiedCharMap α β tnp1 tnp1 p = p := by
  simp [modifiedCharMap_def]

theorem modifiedCharMap_backward (α β : ℝ × ℝ → ℝ) (tnp1 dt : ℝ) (p : ℝ × ℝ) :
    modifiedCharMap α β tnp1 (tnp1 - dt) p = bilinearDeformMap α β (-dt) p := by
  simp [modifiedCharMap_def, sub_sub_cancel_left]

/-- Adjacent cells equipped with nodal $Q^1$ modified velocities map shared vertical interfaces
to the exact same curve for every time `t`. -/
theorem modifiedCharMap_shared_vertical_edge (a b : ℝ × ℝ → ℝ → ℝ) (tnp1 t : ℝ)
    {xL xM xR yB yT : ℝ} (hxL : xL < xM) (hxR : xM < xR) (hy : yB < yT) (y : ℝ) :
    modifiedCharMap
        (modifiedVelX a tnp1 xL xM yB yT) (modifiedVelY b tnp1 xL xM yB yT) tnp1 t (xM, y) =
      modifiedCharMap
        (modifiedVelX a tnp1 xM xR yB yT) (modifiedVelY b tnp1 xM xR yB yT) tnp1 t (xM, y) := by
  ext <;> simp [modifiedVelX_shared_vertical_edge a tnp1 hxL hxR hy y,
    modifiedVelY_shared_vertical_edge b tnp1 hxL hxR hy y]

/-- Adjacent cells equipped with nodal $Q^1$ modified velocities map shared horizontal interfaces
to the exact same curve for every time `t`. -/
theorem modifiedCharMap_shared_horizontal_edge (a b : ℝ × ℝ → ℝ → ℝ) (tnp1 t : ℝ)
    {xL xR yB yM yT : ℝ} (hx : xL < xR) (hyB : yB < yM) (hyT : yM < yT) (x : ℝ) :
    modifiedCharMap
        (modifiedVelX a tnp1 xL xR yB yM) (modifiedVelY b tnp1 xL xR yB yM) tnp1 t (x, yM) =
      modifiedCharMap
        (modifiedVelX a tnp1 xL xR yM yT) (modifiedVelY b tnp1 xL xR yM yT) tnp1 t (x, yM) := by
  ext <;> simp [modifiedVelX_shared_horizontal_edge a tnp1 hx hyB hyT x,
    modifiedVelY_shared_horizontal_edge b tnp1 hx hyB hyT x]

/-- Dynamic upstream region `\widetilde{I}_{i,j}(t)` traced backward from the Eulerian cell
`rectSet xL xR yB yT` along the modified characteristic map (Eq. `\label{eq:dynamic_region}`). -/
def dynamicCellImage (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT : ℝ) : Set (ℝ × ℝ) :=
  modifiedCharMap α β tnp1 t '' rectSet xL xR yB yT

theorem dynamicCellImage_def (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT : ℝ) :
    dynamicCellImage α β tnp1 t xL xR yB yT =
      modifiedCharMap α β tnp1 t '' rectSet xL xR yB yT :=
  rfl

/-- At the terminal time `t = t^{n+1}`, the dynamic region `\widetilde{I}_{i,j}(t^{n+1})`
coincides with the Eulerian cell `I_{i,j} = rectSet xL xR yB yT`. -/
@[simp, grind =]
theorem dynamicCellImage_self (α β : ℝ × ℝ → ℝ) (tnp1 xL xR yB yT : ℝ) :
    dynamicCellImage α β tnp1 tnp1 xL xR yB yT = rectSet xL xR yB yT := by
  simp [dynamicCellImage_def]

/-- First-coordinate time derivative along a modified characteristic line:
`d/dt \widetilde{x}(t; (\xi, \eta, t^{n+1})) = \alpha(\xi, \eta)`
(Eq. `\label{eq:modified_velocity}`). -/
theorem hasDerivAt_modifiedCharMap_fst (α β : ℝ × ℝ → ℝ) (tnp1 : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (modifiedCharMap α β tnp1 s p).1) (α p) t := by
  have hd : HasDerivAt (fun s ↦ p.1 + (s - tnp1) * α p) (0 + 1 * α p) t :=
    (hasDerivAt_const t p.1).add (((hasDerivAt_id' t).sub_const tnp1).mul_const (α p))
  simpa only [modifiedCharMap_fst, zero_add, one_mul] using hd

/-- Second-coordinate time derivative along a modified characteristic line:
`d/dt \widetilde{y}(t; (\xi, \eta, t^{n+1})) = \beta(\xi, \eta)`
(Eq. `\label{eq:modified_velocity}`). -/
theorem hasDerivAt_modifiedCharMap_snd (α β : ℝ × ℝ → ℝ) (tnp1 : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (modifiedCharMap α β tnp1 s p).2) (β p) t := by
  have hd : HasDerivAt (fun s ↦ p.2 + (s - tnp1) * β p) (0 + 1 * β p) t :=
    (hasDerivAt_const t p.2).add (((hasDerivAt_id' t).sub_const tnp1).mul_const (β p))
  simpa only [modifiedCharMap_snd, zero_add, one_mul] using hd

/-- Full planar velocity along a modified characteristic line:
`d/dt (\widetilde{x}(t), \widetilde{y}(t)) = (\alpha(\xi, \eta), \beta(\xi, \eta))`
(Eq. `\label{eq:modified_velocity}`). -/
theorem hasDerivAt_modifiedCharMap (α β : ℝ × ℝ → ℝ) (tnp1 : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedCharMap α β tnp1 s p) (α p, β p) t :=
  (hasDerivAt_modifiedCharMap_fst α β tnp1 p t).prodMk
    (hasDerivAt_modifiedCharMap_snd α β tnp1 p t)

end ModifiedCharacteristics

/-! ### 3. Eulerian–Lagrangian Finite-Volume Moving-Cell Balance Law -/

section ELFVFormulation

/-- Relative convective flux vector `\mathbf{F}(u, x, y, t) = ((a - \alpha) u, (b - \beta) u)`
on the dynamic cell `\widetilde{I}_{i,j}(t)` (Eq. `\label{EL_FV_formulation}`). -/
noncomputable def elConvectiveFluxField
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ)
    (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((a q t - (w q t).1) * u q t, (b q t - (w q t).2) * u q t)

/-- Moving-cell convective boundary integral operator
`\mathcal{F}_{i,j}(u; t) := -\int_{\partial \widetilde{I}_{i,j}(t)} \mathbf{F}(u, x, y, t) \cdot`
`\mathbf{n}\,ds` (Eq. `\label{EL_FV_formulation}`). -/
noncomputable def elFVConvectiveRHS
    (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT : ℝ)
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  -quadBoundaryFlux xL xR yB yT (modifiedCharMap α β tnp1 t)
    (fun q ↦ elConvectiveFluxField a b w u q t)

/-- Moving-cell diffusive volume integral operator
`\mathcal{G}_{i,j}(u; t) := \epsilon \iint_{\widetilde{I}_{i,j}(t)} \Delta u\,dx\,dy`
(Eq. `\label{EL_FV_formulation}`). -/
noncomputable def elFVDiffusiveRHS
    (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT ε : ℝ) (u : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  ε * ∫ q in dynamicCellImage α β tnp1 t xL xR yB yT,
    (deriv (deriv fun x ↦ u (x, q.2) t) q.1 +
      deriv (deriv fun y ↦ u (q.1, y) t) q.2)

theorem elConvectiveFluxField_def
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ)
    (q : ℝ × ℝ) (t : ℝ) :
    elConvectiveFluxField a b w u q t =
      ((a q t - (w q t).1) * u q t, (b q t - (w q t).2) * u q t) :=
  rfl

theorem elFVConvectiveRHS_def
    (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT : ℝ)
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ) :
    elFVConvectiveRHS α β tnp1 t xL xR yB yT a b w u =
      -quadBoundaryFlux xL xR yB yT (modifiedCharMap α β tnp1 t)
        (fun q ↦ elConvectiveFluxField a b w u q t) :=
  rfl

theorem elFVDiffusiveRHS_def
    (α β : ℝ × ℝ → ℝ) (tnp1 t xL xR yB yT ε : ℝ) (u : ℝ × ℝ → ℝ → ℝ) :
    elFVDiffusiveRHS α β tnp1 t xL xR yB yT ε u =
      ε * ∫ q in dynamicCellImage α β tnp1 t xL xR yB yT,
        (deriv (deriv fun x ↦ u (x, q.2) t) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t) q.2) :=
  rfl

/-- **Eulerian–Lagrangian Finite-Volume Moving-Cell Balance Law (`HasDerivWithinAt`)**:
for a classical $C^1$ solution `u` of `u_t + (a u)_x + (b u)_y = ε Δu` on
`\widetilde{I}_{i,j}(t_0)` with modified velocity `w` satisfying `w(q, t_0) = (\alpha(p), \beta(p))`
for `q = modifiedCharMap α β t^{n+1} t_0 p`, the within-`J` time derivative of
`t ↦ \iint_{\widetilde{I}_{i,j}(t)} u(x, y, t) dx dy` at `t_0` equals
`\mathcal{F}_{i,j}(u; t_0) + \mathcal{G}_{i,j}(u; t_0)`
(Eqs. `\label{EL_FV_formulation_derivation}`–`\label{EL_FV_formulation}`). -/
theorem hasDerivWithinAt_elFV_integral
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {tnp1 t₀ ε : ℝ} {J : Set ℝ} (ht₀ : t₀ ∈ J)
    (hinj : ∀ t ∈ J, Set.InjOn (modifiedCharMap α β tnp1 t) (rectSet xL xR yB yT))
    (hJ : ∀ t ∈ J, ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - tnp1) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (modifiedCharMap α β tnp1 t₀ p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ dynamicCellImage α β tnp1 t₀ xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivWithinAt
      (fun t ↦ ∫ q in dynamicCellImage α β tnp1 t xL xR yB yT, u q t)
      (elFVConvectiveRHS α β tnp1 t₀ xL xR yB yT a b w u +
        elFVDiffusiveRHS α β tnp1 t₀ xL xR yB yT ε u)
      J t₀ :=
  hasDerivWithinAt_integral_linearAdvDiff_bilinearDeformMap
    hx hy hα hβ ht₀ hinj hJ hu ha hb hw hpde

/-- **Eulerian–Lagrangian Finite-Volume Moving-Cell Balance Law (`HasDerivAt`)**:
two-sided time derivative counterpart under local `𝓝 t₀` admissibility of `modifiedCharMap`
(Eqs. `\label{EL_FV_formulation_derivation}`–`\label{EL_FV_formulation}`). -/
theorem hasDerivAt_elFV_integral
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {tnp1 t₀ ε : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (modifiedCharMap α β tnp1 t) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - tnp1) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (modifiedCharMap α β tnp1 t₀ p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ dynamicCellImage α β tnp1 t₀ xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivAt
      (fun t ↦ ∫ q in dynamicCellImage α β tnp1 t xL xR yB yT, u q t)
      (elFVConvectiveRHS α β tnp1 t₀ xL xR yB yT a b w u +
        elFVDiffusiveRHS α β tnp1 t₀ xL xR yB yT ε u)
      t₀ :=
  hasDerivAt_integral_linearAdvDiff_bilinearDeformMap
    hx hy hα hβ hadm hu ha hb hw hpde

/-- **Shared Vertical Interface Flux Cancellation for Piecewise-$Q^1$ Modified Velocities**:
for two horizontally adjacent cells `[xL, xM] × [yB, yT]` and `[xM, xR] × [yB, yT]` using nodal
$Q^1$ modified velocities `(modifiedVelX, modifiedVelY)`, the outward relative convective fluxes
across their shared deformed vertical edge cancel identically. -/
theorem elFV_shared_vertical_edge_flux_cancel
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ)
    (tnp1 t : ℝ) {xL xM xR yB yT : ℝ} (hxL : xL < xM) (hxR : xM < xR) (hy : yB < yT) :
    rightEdgeFlux xM yB yT
        (modifiedCharMap (modifiedVelX a tnp1 xL xM yB yT) (modifiedVelY b tnp1 xL xM yB yT) tnp1 t)
        (fun q ↦ elConvectiveFluxField a b w u q t) +
      leftEdgeFlux xM yB yT
        (modifiedCharMap (modifiedVelX a tnp1 xM xR yB yT) (modifiedVelY b tnp1 xM xR yB yT) tnp1 t)
        (fun q ↦ elConvectiveFluxField a b w u q t) = 0 :=
  rightEdgeFlux_add_leftEdgeFlux_eq_zero xM yB yT
    (modifiedCharMap_shared_vertical_edge a b tnp1 t hxL hxR hy) _

/-- **Shared Horizontal Interface Flux Cancellation for Piecewise-$Q^1$ Modified Velocities**:
for two vertically adjacent cells `[xL, xR] × [yB, yM]` and `[xL, xR] × [yM, yT]` using nodal
$Q^1$ modified velocities `(modifiedVelX, modifiedVelY)`, the outward relative convective fluxes
across their shared deformed horizontal edge cancel identically. -/
theorem elFV_shared_horizontal_edge_flux_cancel
    (a b : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ → ℝ)
    (tnp1 t : ℝ) {xL xR yB yM yT : ℝ} (hx : xL < xR) (hyB : yB < yM) (hyT : yM < yT) :
    topEdgeFlux xL xR yM
        (modifiedCharMap (modifiedVelX a tnp1 xL xR yB yM) (modifiedVelY b tnp1 xL xR yB yM) tnp1 t)
        (fun q ↦ elConvectiveFluxField a b w u q t) +
      bottomEdgeFlux xL xR yM
        (modifiedCharMap (modifiedVelX a tnp1 xL xR yM yT) (modifiedVelY b tnp1 xL xR yM yT) tnp1 t)
        (fun q ↦ elConvectiveFluxField a b w u q t) = 0 :=
  topEdgeFlux_add_bottomEdgeFlux_eq_zero xL xR yM
    (modifiedCharMap_shared_horizontal_edge a b tnp1 t hx hyB hyT) _

/-- **Horizontal Cell-Subdivision Convective Flux Additivity**: summing `elFVConvectiveRHS`
across horizontally adjacent subcells `[xL, xM] × [yB, yT]` and `[xM, xR] × [yB, yT]` cancels
the interior vertical interface flux and yields `elFVConvectiveRHS` on `[xL, xR] × [yB, yT]`. -/
theorem elFV_flux_add_horizontal_adj
    (xL xM xR yB yT tnp1 t : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {a b : ℝ × ℝ → ℝ → ℝ} {w : ℝ × ℝ → ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ → ℝ}
    (hF : Continuous (fun q ↦ elConvectiveFluxField a b w u q t)) :
    elFVConvectiveRHS α β tnp1 t xL xM yB yT a b w u +
      elFVConvectiveRHS α β tnp1 t xM xR yB yT a b w u =
      elFVConvectiveRHS α β tnp1 t xL xR yB yT a b w u := by
  have hΦ : ContDiff ℝ 1 (modifiedCharMap α β tnp1 t) :=
    hα.contDiff_bilinearDeformMap hβ (t - tnp1)
  simp only [elFVConvectiveRHS_def]
  have hadd := quadBoundaryFlux_add_horizontal_adj xL xM xR yB yT hΦ hF
  linarith

/-- **Vertical Cell-Subdivision Convective Flux Additivity**: summing `elFVConvectiveRHS`
across vertically adjacent subcells `[xL, xR] × [yB, yM]` and `[xL, xR] × [yM, yT]` cancels
the interior horizontal interface flux and yields `elFVConvectiveRHS` on `[xL, xR] × [yB, yT]`. -/
theorem elFV_flux_add_vertical_adj
    (xL xR yB yM yT tnp1 t : ℝ)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {a b : ℝ × ℝ → ℝ → ℝ} {w : ℝ × ℝ → ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ → ℝ}
    (hF : Continuous (fun q ↦ elConvectiveFluxField a b w u q t)) :
    elFVConvectiveRHS α β tnp1 t xL xR yB yM a b w u +
      elFVConvectiveRHS α β tnp1 t xL xR yM yT a b w u =
      elFVConvectiveRHS α β tnp1 t xL xR yB yT a b w u := by
  have hΦ : ContDiff ℝ 1 (modifiedCharMap α β tnp1 t) :=
    hα.contDiff_bilinearDeformMap hβ (t - tnp1)
  simp only [elFVConvectiveRHS_def]
  have hadd := quadBoundaryFlux_add_vertical_adj xL xR yB yM yT hΦ hF
  linarith

/-- **Pure Lagrangian Advection Mass Conservation**: when diffusion vanishes (`ε = 0`) and the
characteristic velocity `(α, β)` coincides with `(a, b)` on `\widetilde{I}_{i,j}(t_0)` for a
conservation-law solution `u_t + (a u)_x + (b u)_y = 0`, the time derivative of the moving-cell
mass vanishes identically. -/
theorem hasDerivAt_elFV_lagrangian_eq_zero
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {tnp1 t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (modifiedCharMap α β tnp1 t) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - tnp1) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    (hw_match : ∀ p ∈ rectSet xL xR yB yT,
      (a (modifiedCharMap α β tnp1 t₀ p) t₀, b (modifiedCharMap α β tnp1 t₀ p) t₀) =
        (α p, β p))
    (hpde : ∀ q ∈ dynamicCellImage α β tnp1 t₀ xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 = 0) :
    HasDerivAt
      (fun t ↦ ∫ q in dynamicCellImage α β tnp1 t xL xR yB yT, u q t)
      0 t₀ :=
  hasDerivAt_integral_lagrangianAdv_eq_zero hx hy hα hβ hadm hu ha hb hw_match hpde

end ELFVFormulation

/-! ### 4. Remark 2.1: Empirical Time-Step Constraints and Quadrilateral Non-Degeneracy -/

section RemarkTimeStepConstraint

/-- Jacobian positivity time-step bound `Δt_1 := 1 / (2 * maxGrad)` from an $L^\infty$ bound
`maxGrad` on the spatial partial derivatives of `(α, β)` (Remark 2.1,
Eqs. `\label{eq:empirical_time_step_estimate_2}`–`\label{eq:empirical_time_step_estimate_3}`). -/
noncomputable def empiricalTimeStep1 (maxGrad : ℝ) : ℝ :=
  1 / (2 * maxGrad)

/-- Residual convective CFL time-step bound
`Δt_2 := cfl / (maxDiffA / dx + maxDiffB / dy)` for the relative velocity discrepancy
`(a - α, b - β)` (Remark 2.1, Eq. `\label{eq:empirical_time_step_estimate_1}`). -/
noncomputable def empiricalTimeStep2 (cfl dx dy maxDiffA maxDiffB : ℝ) : ℝ :=
  convectiveCFLStep cfl dx dy maxDiffA maxDiffB

/-- Spatial $Q^1$ corner-interpolation error bound `(1/8) * Mxx * dx^2 + (1/8) * Myy * dy^2`
controlling the $O(\Delta x^2 + \Delta y^2)$ velocity approximation residual at $t^{n+1}$
(Remark 2.1, Eq. `\label{eq:time_constraint_es}`). -/
noncomputable def q1InterpErrorBound (dx dy Mxx Myy : ℝ) : ℝ :=
  (1 / 8) * Mxx * dx ^ 2 + (1 / 8) * Myy * dy ^ 2

/-- Diffusive-scaling time-step bound `Δt_3 := √(cfl * min dx dy / (4 * velRate))` balancing the
$O(\Delta t) + O(\Delta x^2 + \Delta y^2)$ modified-velocity discrepancy against the residual
convective CFL condition (Remark 2.1, Eq. `\label{eq:time_constraint_es}`). -/
noncomputable def empiricalTimeStep3 (cfl dx dy velRate : ℝ) : ℝ :=
  Real.sqrt (cfl * min dx dy / (4 * velRate))

/-- Combined admissible Eulerian–Lagrangian time-step bound `min Δt_1 (min Δt_2 Δt_3)`
(Remark 2.1). -/
noncomputable def admissibleELTimeStep (cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ) : ℝ :=
  min (empiricalTimeStep1 maxGrad)
    (min (empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB)
      (empiricalTimeStep3 cfl dx dy velRate))

theorem empiricalTimeStep1_def (maxGrad : ℝ) :
    empiricalTimeStep1 maxGrad = 1 / (2 * maxGrad) :=
  rfl

theorem empiricalTimeStep2_def (cfl dx dy maxDiffA maxDiffB : ℝ) :
    empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB =
      convectiveCFLStep cfl dx dy maxDiffA maxDiffB :=
  rfl

theorem q1InterpErrorBound_def (dx dy Mxx Myy : ℝ) :
    q1InterpErrorBound dx dy Mxx Myy = (1 / 8) * Mxx * dx ^ 2 + (1 / 8) * Myy * dy ^ 2 :=
  rfl

theorem empiricalTimeStep3_def (cfl dx dy velRate : ℝ) :
    empiricalTimeStep3 cfl dx dy velRate = Real.sqrt (cfl * min dx dy / (4 * velRate)) :=
  rfl

theorem admissibleELTimeStep_def (cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ) :
    admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate =
      min (empiricalTimeStep1 maxGrad)
        (min (empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB)
          (empiricalTimeStep3 cfl dx dy velRate)) :=
  rfl

theorem empiricalTimeStep1_pos {maxGrad : ℝ} (hG : 0 < maxGrad) :
    0 < empiricalTimeStep1 maxGrad := by
  rw [empiricalTimeStep1_def]
  positivity

theorem empiricalTimeStep2_pos {cfl dx dy maxDiffA maxDiffB : ℝ}
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy)
    (hA : 0 ≤ maxDiffA) (hB : 0 ≤ maxDiffB) (hpos : 0 < maxDiffA ∨ 0 < maxDiffB) :
    0 < empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB :=
  convectiveCFLStep_pos hcfl hdx hdy hA hB hpos

theorem empiricalTimeStep2_eq_mul_div (cfl : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (maxDiffA maxDiffB : ℝ) :
    empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB =
      (cfl * dx * dy) / (dy * maxDiffA + dx * maxDiffB) :=
  convectiveCFLStep_eq_mul_div cfl hdx hdy maxDiffA maxDiffB

theorem empiricalTimeStep3_pos {cfl dx dy velRate : ℝ}
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy) (hv : 0 < velRate) :
    0 < empiricalTimeStep3 cfl dx dy velRate := by
  rw [empiricalTimeStep3_def, Real.sqrt_pos]
  have hmin : 0 < min dx dy := lt_min hdx hdy
  positivity

theorem admissibleELTimeStep_pos {cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ}
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy) (hG : 0 < maxGrad)
    (hA : 0 ≤ maxDiffA) (hB : 0 ≤ maxDiffB) (hpos : 0 < maxDiffA ∨ 0 < maxDiffB)
    (hv : 0 < velRate) :
    0 < admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate :=
  lt_min (empiricalTimeStep1_pos hG)
    (lt_min (empiricalTimeStep2_pos hcfl hdx hdy hA hB hpos)
      (empiricalTimeStep3_pos hcfl hdx hdy hv))

theorem admissibleELTimeStep_le_empiricalTimeStep1
    (cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ) :
    admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate ≤
      empiricalTimeStep1 maxGrad :=
  min_le_left _ _

theorem admissibleELTimeStep_le_empiricalTimeStep2
    (cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ) :
    admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate ≤
      empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem admissibleELTimeStep_le_empiricalTimeStep3
    (cfl dx dy maxGrad maxDiffA maxDiffB velRate : ℝ) :
    admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate ≤
      empiricalTimeStep3 cfl dx dy velRate :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- **Jacobian Positivity under `empiricalTimeStep1`**: whenever all four partial derivatives of
`α` and `β` at `p` have magnitude at most `maxGrad > 0` and `|τ| < empiricalTimeStep1 maxGrad`,
the deformation Jacobian determinant `bilinearJacobianDet α β τ p` is strictly positive. -/
theorem bilinearJacobianDet_pos_of_abs_lt_empiricalTimeStep1
    {α β : ℝ × ℝ → ℝ} {τ maxGrad : ℝ} {p : ℝ × ℝ} (hG : 0 < maxGrad)
    (hαx : |deriv (fun x ↦ α (x, p.2)) p.1| ≤ maxGrad)
    (hαy : |deriv (fun y ↦ α (p.1, y)) p.2| ≤ maxGrad)
    (hβx : |deriv (fun x ↦ β (x, p.2)) p.1| ≤ maxGrad)
    (hβy : |deriv (fun y ↦ β (p.1, y)) p.2| ≤ maxGrad)
    (hτ : |τ| < empiricalTimeStep1 maxGrad) :
    0 < bilinearJacobianDet α β τ p := by
  have hprod : 2 * |τ| * maxGrad < 1 := by
    rw [empiricalTimeStep1_def] at hτ
    have hmul := mul_lt_mul_of_pos_right hτ (by positivity : 0 < 2 * maxGrad)
    have hcancel : 1 / (2 * maxGrad) * (2 * maxGrad) = 1 :=
      one_div_mul_cancel (by positivity)
    linarith
  have hge := bilinearJacobianDet_ge_of_abs_deriv_le hαx hαy hβx hβy hprod.le
  linarith

/-- **Residual Convective CFL Satisfaction under `empiricalTimeStep2`**
(Eq. `\label{eq:empirical_time_step_estimate_1}`). -/
theorem courant_sum_le_of_le_empiricalTimeStep2
    {cfl dx dy maxDiffA maxDiffB dt : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hA : 0 ≤ maxDiffA) (hB : 0 ≤ maxDiffB)
    (hpos : 0 < maxDiffA ∨ 0 < maxDiffB)
    (hdt : dt ≤ empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB) :
    dt * maxDiffA / dx + dt * maxDiffB / dy ≤ cfl :=
  courant_sum_le_of_le_convectiveCFLStep hdx hdy hA hB hpos hdt

/-- **Square-Root Mesh Scaling Law**:
`empiricalTimeStep3 cfl dx dy velRate = √(cfl / (4 * velRate)) * √(min dx dy)`. -/
theorem empiricalTimeStep3_eq_const_mul_sqrt_min
    {cfl dx dy velRate : ℝ} (hcfl : 0 ≤ cfl) (hv : 0 ≤ velRate) :
    empiricalTimeStep3 cfl dx dy velRate =
      Real.sqrt (cfl / (4 * velRate)) * Real.sqrt (min dx dy) := by
  rw [empiricalTimeStep3_def,
    show cfl * min dx dy / (4 * velRate) = (cfl / (4 * velRate)) * min dx dy by ring,
    Real.sqrt_mul (by positivity)]

/-- **Combined $O(\Delta t) + O(\Delta x^2 + \Delta y^2)$ Velocity Discrepancy Bound Along Modified
Characteristics**: if `a(·, t^{n+1})` is $C^2$ on `rectSet xL xR yB yT` with second-derivative
bounds `Mxx, Myy` and temporal drift along `modifiedCharMap` bounded by `velRate * |t - t^{n+1}|`,
then `|a(q, t) - modifiedVelX a tnp1 xL xR yB yT p| ≤ velRate * |t - t^{n+1}| + q1InterpErrorBound`.
-/
theorem abs_sub_modifiedVelX_along_char_le
    {xL xR yB yT Mxx Myy tnp1 t velRate : ℝ}
    (hx : xL < xR) (hy : yB < yT) {α β : ℝ × ℝ → ℝ}
    {a : ℝ × ℝ → ℝ → ℝ} (ha : ContDiff ℝ 2 (fun q ↦ a q tnp1))
    (hMxx : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun x ↦ a (x, q.2) tnp1) q.1| ≤ Mxx)
    (hMyy : ∀ q ∈ rectSet xL xR yB yT, |deriv (deriv fun y ↦ a (q.1, y) tnp1) q.2| ≤ Myy)
    {p : ℝ × ℝ} (hp : p ∈ rectSet xL xR yB yT)
    (htime : |a (modifiedCharMap α β tnp1 t p) t - a p tnp1| ≤ velRate * |t - tnp1|) :
    |a (modifiedCharMap α β tnp1 t p) t - modifiedVelX a tnp1 xL xR yB yT p| ≤
      velRate * |t - tnp1| + q1InterpErrorBound (xR - xL) (yT - yB) Mxx Myy := by
  have hspace := abs_sub_modifiedVelX_le hx hy ha hMxx hMyy hp
  have htri : |a (modifiedCharMap α β tnp1 t p) t - modifiedVelX a tnp1 xL xR yB yT p| ≤
      |a (modifiedCharMap α β tnp1 t p) t - a p tnp1| +
        |a p tnp1 - modifiedVelX a tnp1 xL xR yB yT p| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_add_le (a (modifiedCharMap α β tnp1 t p) t - a p tnp1)
        (a p tnp1 - modifiedVelX a tnp1 xL xR yB yT p)
  rw [q1InterpErrorBound_def]
  linarith

/-- **Residual CFL Bound under `empiricalTimeStep3`**:
when `0 ≤ dt ≤ empiricalTimeStep3 cfl dx dy velRate` and the spatial $Q^1$ interpolation error
`errSpatial` satisfies `0 ≤ errSpatial ≤ velRate * dt` (the
$\Delta t \sim \sqrt{\min\{\Delta x, \Delta y\}}$ regime), the residual convective Courant sum
`dt * (velRate * dt + errSpatial) * (1/dx + 1/dy)` is bounded by `cfl`. -/
theorem courant_sum_le_of_le_empiricalTimeStep3
    {cfl dx dy velRate errSpatial dt : ℝ}
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy) (hv : 0 < velRate)
    (hdt0 : 0 ≤ dt) (hdt : dt ≤ empiricalTimeStep3 cfl dx dy velRate)
    (herr0 : 0 ≤ errSpatial) (herr : errSpatial ≤ velRate * dt) :
    dt * (velRate * dt + errSpatial) / dx + dt * (velRate * dt + errSpatial) / dy ≤ cfl := by
  have hmin_pos : 0 < min dx dy := lt_min hdx hdy
  have hsq_le : dt ^ 2 ≤ cfl * min dx dy / (4 * velRate) := by
    rw [empiricalTimeStep3_def] at hdt
    calc dt ^ 2 ≤ Real.sqrt (cfl * min dx dy / (4 * velRate)) ^ 2 :=
          pow_le_pow_left₀ hdt0 hdt 2
      _ = cfl * min dx dy / (4 * velRate) := Real.sq_sqrt (by positivity)
  have hterm_min : dt * (velRate * dt) / min dx dy ≤ cfl / 4 := by
    rw [div_le_iff₀ hmin_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 4 * velRate)
    have hcancel : 4 * velRate * (cfl * min dx dy / (4 * velRate)) = cfl * min dx dy :=
      mul_div_cancel₀ _ (by positivity)
    linarith [show dt * (velRate * dt) = velRate * dt ^ 2 by ring]
  have hsum_le : dt * (velRate * dt + errSpatial) ≤ 2 * (dt * (velRate * dt)) := by
    nlinarith [mul_nonneg hdt0 (sub_nonneg.mpr herr)]
  have h1 : dt * (velRate * dt + errSpatial) / dx ≤ cfl / 2 := by
    calc dt * (velRate * dt + errSpatial) / dx
        ≤ dt * (velRate * dt + errSpatial) / min dx dy :=
          div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left dx dy)
      _ ≤ (2 * (dt * (velRate * dt))) / min dx dy :=
          div_le_div_of_nonneg_right hsum_le hmin_pos.le
      _ = 2 * (dt * (velRate * dt) / min dx dy) := by ring
      _ ≤ 2 * (cfl / 4) := by linarith
      _ = cfl / 2 := by ring
  have h2 : dt * (velRate * dt + errSpatial) / dy ≤ cfl / 2 := by
    calc dt * (velRate * dt + errSpatial) / dy
        ≤ dt * (velRate * dt + errSpatial) / min dx dy :=
          div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right dx dy)
      _ ≤ (2 * (dt * (velRate * dt))) / min dx dy :=
          div_le_div_of_nonneg_right hsum_le hmin_pos.le
      _ = 2 * (dt * (velRate * dt) / min dx dy) := by ring
      _ ≤ 2 * (cfl / 4) := by linarith
      _ = cfl / 2 := by ring
  linarith

/-- **Four-Corner Triangle Area Positivity Equivalence (Remark 2.1, Eq.
`\label{eq:empirical_time_step_estimate_2}`)**: on a non-degenerate Eulerian cell
`rectSet xL xR yB yT` (`xL < xR`, `yB < yT`) with bilinear modified velocity `(α, β)`, all four
corner signed triangle areas `\triangle_l(\widetilde{I}_{i,j}(t))` (`l ∈ {LB, RB, LT, RT}`) are
strictly positive if and only if `0 < bilinearJacobianDet α β (t - t^{n+1}) p` holds at every
point `p ∈ rectSet xL xR yB yT`. -/
theorem elCell_quadCornerAreas_pos_iff_jacobianDet_pos
    {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (tnp1 t : ℝ) :
    (0 < quadCornerAreaLB xL xR yB yT (modifiedCharMap α β tnp1 t) ∧
      0 < quadCornerAreaRB xL xR yB yT (modifiedCharMap α β tnp1 t) ∧
      0 < quadCornerAreaLT xL xR yB yT (modifiedCharMap α β tnp1 t) ∧
      0 < quadCornerAreaRT xL xR yB yT (modifiedCharMap α β tnp1 t)) ↔
      ∀ p ∈ rectSet xL xR yB yT, 0 < bilinearJacobianDet α β (t - tnp1) p :=
  quadCornerAreas_pos_iff_forall_rectSet_bilinearJacobianDet_pos hx hy hα hβ (t - tnp1)

/-- **Explicit Backward-Step Jacobian Determinant Expansion (Remark 2.1, Eq.
`\label{eq:empirical_time_step_estimate_3}`)**: for `τ = -Δt`,
`J = 1 - Δt (α_x + β_y) + Δt^2 (α_x β_y - α_y β_x)`. -/
theorem elCell_bilinearJacobianDet_backward_eq
    (α β : ℝ × ℝ → ℝ) (dt : ℝ) (p : ℝ × ℝ) :
    bilinearJacobianDet α β (-dt) p =
      1 - dt * (deriv (fun x ↦ α (x, p.2)) p.1 + deriv (fun y ↦ β (p.1, y)) p.2) +
        dt ^ 2 * (deriv (fun x ↦ α (x, p.2)) p.1 * deriv (fun y ↦ β (p.1, y)) p.2 -
          deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1) :=
  bilinearJacobianDet_neg_eq α β dt p

/-- **Combined Admissible Time-Step Theorem (Remark 2.1)**: if `0 ≤ dt` is strictly smaller than
`admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate` on a cell `rectSet xL xR yB yT`
(`xL < xR`, `yB < yT`) whose bilinear modified velocity `(α, β)` has partial derivatives bounded
by `maxGrad`, then:
(1) `bilinearJacobianDet α β (-dt) p > 0` everywhere on `rectSet xL xR yB yT`,
(2) all four corner triangles `\triangle_l(\widetilde{I}_{i,j}(t^{n+1} - dt))` have strictly
    positive area,
(3) the residual convective Courant sum is bounded by `cfl`, and
(4) `dt ≤ √(cfl / (4 * velRate)) * √(min dx dy)`. -/
theorem admissibleELTimeStep_guarantees
    {xL xR yB yT cfl dx dy maxGrad maxDiffA maxDiffB velRate tnp1 dt : ℝ}
    (hx : xL < xR) (hy : yB < yT)
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy) (hG : 0 < maxGrad)
    (hA : 0 ≤ maxDiffA) (hB : 0 ≤ maxDiffB) (hpos : 0 < maxDiffA ∨ 0 < maxDiffB)
    (hv : 0 < velRate)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (hαx : ∀ p ∈ rectSet xL xR yB yT, |deriv (fun x ↦ α (x, p.2)) p.1| ≤ maxGrad)
    (hαy : ∀ p ∈ rectSet xL xR yB yT, |deriv (fun y ↦ α (p.1, y)) p.2| ≤ maxGrad)
    (hβx : ∀ p ∈ rectSet xL xR yB yT, |deriv (fun x ↦ β (x, p.2)) p.1| ≤ maxGrad)
    (hβy : ∀ p ∈ rectSet xL xR yB yT, |deriv (fun y ↦ β (p.1, y)) p.2| ≤ maxGrad)
    (hdt0 : 0 ≤ dt)
    (hdt : dt < admissibleELTimeStep cfl dx dy maxGrad maxDiffA maxDiffB velRate) :
    (∀ p ∈ rectSet xL xR yB yT, 0 < bilinearJacobianDet α β (-dt) p) ∧
      (0 < quadCornerAreaLB xL xR yB yT (modifiedCharMap α β tnp1 (tnp1 - dt)) ∧
        0 < quadCornerAreaRB xL xR yB yT (modifiedCharMap α β tnp1 (tnp1 - dt)) ∧
        0 < quadCornerAreaLT xL xR yB yT (modifiedCharMap α β tnp1 (tnp1 - dt)) ∧
        0 < quadCornerAreaRT xL xR yB yT (modifiedCharMap α β tnp1 (tnp1 - dt))) ∧
      (dt * maxDiffA / dx + dt * maxDiffB / dy ≤ cfl) ∧
      (dt ≤ Real.sqrt (cfl / (4 * velRate)) * Real.sqrt (min dx dy)) := by
  have hdt1 : dt < empiricalTimeStep1 maxGrad :=
    hdt.trans_le (admissibleELTimeStep_le_empiricalTimeStep1 ..)
  have hdt2 : dt ≤ empiricalTimeStep2 cfl dx dy maxDiffA maxDiffB :=
    hdt.le.trans (admissibleELTimeStep_le_empiricalTimeStep2 ..)
  have hdt3 : dt ≤ empiricalTimeStep3 cfl dx dy velRate :=
    hdt.le.trans (admissibleELTimeStep_le_empiricalTimeStep3 ..)
  have hJ : ∀ p ∈ rectSet xL xR yB yT, 0 < bilinearJacobianDet α β (-dt) p := fun p hp ↦
    bilinearJacobianDet_pos_of_abs_lt_empiricalTimeStep1 hG
      (hαx p hp) (hαy p hp) (hβx p hp) (hβy p hp)
      (by rwa [abs_neg, abs_of_nonneg hdt0])
  have hareas := (elCell_quadCornerAreas_pos_iff_jacobianDet_pos hx hy hα hβ tnp1 (tnp1 - dt)).mpr
    (fun p hp ↦ by simpa [sub_sub_cancel_left] using hJ p hp)
  refine ⟨hJ, hareas, courant_sum_le_of_le_empiricalTimeStep2 hdx hdy hA hB hpos hdt2, ?_⟩
  rwa [← empiricalTimeStep3_eq_const_mul_sqrt_min hcfl.le hv.le]

end RemarkTimeStepConstraint

end Papers.arxiv_2406_01479
