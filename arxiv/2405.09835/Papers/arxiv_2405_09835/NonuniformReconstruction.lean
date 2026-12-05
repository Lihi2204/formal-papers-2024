module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Third-Order Nonuniform WENO-AO3 and ENO3 Spatial Reconstruction

Formalizes the nonuniform spatial polynomial reconstruction procedures (third-order WENO-AO3 and
third-order ENO3) from the Appendix of:

> Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang,
> *A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar
> nonlinear conservation laws* (`arxiv-2405.09835`).

## Mathematical structure

1. **Local cell coordinate and polynomial cell-average functional**:
   - `cellLocalCoord` and `evalCellPoly` map $x \in I_j = [x_j - \Delta x_j / 2, x_j + \Delta x_j /
     2]$ to $s = (x - x_j) / \Delta x_j \in [-1/2, 1/2]$ and evaluate $P(s)$.
   - `polyScaledAvg` defines the $\mathbb{R}$-linear scaled cell-average functional
     $(s_R - s_L)^{-1} \int_{s_L}^{s_R} P(s)\,ds$, bridged to physical cell averages via
     `integral_evalCellPoly_div_eq_polyScaledAvg`, evaluated in closed form on quadratic
     polynomials (`polyScaledAvg_quadratic`), and shown to determine polynomials of degree $\le 1$
     and $\le 2$ uniquely (`eq_of_natDegree_le_one_of_polyScaledAvg_eq`,
     `eq_of_natDegree_le_two_of_polyScaledAvg_eq`).
2. **Repaired third-order nonuniform WENO-AO3 reconstruction**:
   - Stencil polynomials `wenoAO3CenterPoly`, `wenoAO3LeftPoly`, and `wenoAO3RightPoly` on genuine
     cell averages, proved equivalent to the typo-repaired rational formulas evaluated at the
     $s$-scaled cell integrals $\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$, with exact cell
     averages and exact polynomial reproduction (`wenoAO3CenterPoly_reproduces_deg_le_two`,
     `wenoAO3LeftPoly_reproduces_deg_le_one`, `wenoAO3RightPoly_reproduces_deg_le_one`).
   - Genuine 1D $L^2$ Jiang–Shu smoothness indicator `jiangShuSmoothness1D`, closed-form evaluation
     (`jiangShuSmoothness1D_linear_eq`, `jiangShuSmoothness1D_quadratic_eq`), and exact equality
     with the repaired rational indicators `wenoAO3BetaC`, `wenoAO3BetaL`, `wenoAO3BetaR`.
   - Normalized weights `wenoAO3Weight` and full reconstruction `wenoAO3ReconPoly`, bridged
     identically to Layer 3 `cwenoRecon` (`wenoAO3ReconPoly_eq_cwenoRecon`), giving partition of
     unity, unconditional center cell-average conservation (`wenoAO3ReconPoly_cellAvg_center`),
     constant reproduction (`wenoAO3ReconPoly_const`), and recovery of `wenoAO3CenterPoly` when
     `wenoAO3Tau = 0`.
3. **Repaired third-order nonuniform ENO3 reconstruction**:
   - Nonuniform cell-midpoint divided differences `enoDivDiff1` and `enoDivDiff2`, repaired left
     and right quadratic stencils `eno3LeftPoly` and `eno3RightPoly`, adaptive selector
     `eno3ReconPoly`, unconditional center cell-average conservation
     (`eno3ReconPoly_cellAvg_center`), degree-$\le 2$ reproduction
     (`eno3ReconPoly_reproduces_deg_le_two`), and oscillation-free shock-avoidance witnesses
     (`eno3ReconPoly_shock_left`, `eno3ReconPoly_shock_right`).
4. **Formal source-errata disproofs**:
   - Compiling counterexamples for `paperLiteralWenoAc`, `paperLiteralWenoAl`, `paperLiteralWenoAr`,
     `paperLiteralWenoBetaC`, `paperLiteralWenoUnnormSum`, and `paperLiteralEnoLeftA`.

## Main declarations

- Local coordinates & histopolation: `cellLocalCoord`, `evalCellPoly`, `polyScaledAvg`,
  `integral_evalCellPoly_div_eq_polyScaledAvg`, `polyScaledAvg_quadratic`,
  `eq_of_natDegree_le_one_of_polyScaledAvg_eq`, `eq_of_natDegree_le_two_of_polyScaledAvg_eq`.
- WENO-AO3 reconstruction: `wenoAO3Gamma`, `wenoAO3LinearWeights`, `wenoAO3CenterPoly`,
  `wenoAO3LeftPoly`, `wenoAO3RightPoly`, `wenoAO3CenterPoly_reproduces_deg_le_two`,
  `wenoAO3LeftPoly_reproduces_deg_le_one`, `wenoAO3RightPoly_reproduces_deg_le_one`,
  `jiangShuSmoothness1D`, `jiangShuSmoothness1D_quadratic_eq`, `wenoAO3BetaC`, `wenoAO3BetaL`,
  `wenoAO3BetaR`, `wenoAO3BetaC_eq_jiangShuSmoothness1D`, `wenoAO3BetaL_eq_jiangShuSmoothness1D`,
  `wenoAO3BetaR_eq_jiangShuSmoothness1D`, `wenoAO3Tau`, `wenoAO3DefaultEps`, `wenoAO3RawWeight`,
  `wenoAO3Weight`, `wenoAO3ReconPoly`, `wenoAO3ReconPoly_eq_cwenoRecon`,
  `wenoAO3ReconPoly_cellAvg_center`, `wenoAO3ReconPoly_const`,
  `wenoAO3ReconPoly_eq_center_of_tau_zero`.
- ENO3 reconstruction: `enoDivDiff1`, `enoDivDiff2`, `eno3LeftPoly`, `eno3RightPoly`,
  `eno3ReconPoly`, `eno3LeftPoly_reproduces_deg_le_two`, `eno3RightPoly_reproduces_deg_le_two`,
  `eno3ReconPoly_cellAvg_center`, `eno3ReconPoly_reproduces_deg_le_two`,
  `eno3ReconPoly_shock_left`, `eno3ReconPoly_shock_right`.
- Source-errata witnesses: `paperLiteralWenoAc`, `paperLiteralWenoAl`, `paperLiteralWenoAr`,
  `paperLiteralWenoBetaC`, `paperLiteralWenoUnnormSum`, `paperLiteralEnoLeftA`.

## Source correspondence

- `sec_appendix.tex` (`\label{sec:appendices}`, lines 1–205):
  - Lines 4–102: Third-order nonuniform WENO-AO3 stencil polynomials, smoothness indicators,
    nonlinear weights, and compact polynomial combination.
  - Lines 104–204: Third-order nonuniform ENO3 divided-difference stencil selection and quadratic
    stencil polynomials.

## Formalization notes

In `sec_appendix.tex`, the rational polynomial-coefficient and
smoothness-indicator formulas write $\bar{u}_i$ where the symbolic derivation substituted the
$s$-scaled cell integrals $\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$, and contain five
transcription typos:
1. Line 21 ($a_c$ in WENO-AO3): prints $\Delta x_{j+1}^3$ instead of $\Delta x_j^3$ on the
   $\bar{u}_{j+1}$ term (`paperLiteralWenoAc_const_ne_zero`).
2. Line 53 ($a_l$ in WENO-AO3): unscaled $\hat{u}_i$ vs $\bar{u}_i$ convention
   (`paperLiteralWenoAl_const_ne_zero`).
3. Line 64 ($a_r$ in WENO-AO3): uses shifted data $(\bar{u}_{j-1}, \bar{u}_j)$ instead of
   $(\bar{u}_j, \bar{u}_{j+1})$ (`paperLiteralWenoAr_counterexamples`).
4. Lines 73–74 ($\beta_c$ in WENO-AO3): prints $\Delta x_{j+1}^2$ instead of $\Delta x_j^2$ in two
   places (`paperLiteralWenoBetaC_const_pos`).
5. Lines 88–90 ($w_c, w_l, w_r$ in WENO-AO3): omits normalization by $w_c + w_l + w_r$
   (`paperLiteralWenoUnnormSum_gt_one`).
6. Line 121 ($a$ in ENO3 left stencil): prints $(\Delta x_{j-2} + 2\Delta x_{j-1} + \Delta
   x_{j-1})$ instead of $(\Delta x_{j-2} + 2\Delta x_{j-1} + \Delta x_j)$, and line 152 omits the
   subscript $j$ on $\bar{u}_j$ (`paperLiteralEnoLeftA_const_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### Local Cell Coordinate and Polynomial Cell-Average Functional -/

section CellLocalCoordinate

/-- Local cell coordinate $s = (x - x_{\mathrm{mid}}) / \Delta x_0$ mapping the physical cell
$[x_{\mathrm{mid}} - \Delta x_0 / 2, x_{\mathrm{mid}} + \Delta x_0 / 2]$ onto $[-1/2, 1/2]$. -/
noncomputable def cellLocalCoord (xMid dx0 x : ℝ) : ℝ :=
  (x - xMid) / dx0

/-- Physical-space evaluation $x \mapsto P((x - x_{\mathrm{mid}}) / \Delta x_0)$ of a polynomial
`P : Polynomial ℝ` expressed in the local cell coordinate. -/
noncomputable def evalCellPoly (xMid dx0 : ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  P.eval (cellLocalCoord xMid dx0 x)

/-- Bundled $\mathbb{R}$-linear cell-average functional
$$P \longmapsto (s_R - s_L)^{-1} \int_{s_L}^{s_R} P(s)\,ds$$
on univariate real polynomials over the scaled interval $[s_L, s_R]$. -/
noncomputable def polyScaledAvg (sL sR : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun P := (sR - sL)⁻¹ * ∫ s in sL..sR, P.eval s
  map_add' P Q := by
    simp only [Polynomial.eval_add]
    rw [intervalIntegral.integral_add ((Polynomial.continuous P).intervalIntegrable sL sR)
      ((Polynomial.continuous Q).intervalIntegrable sL sR), mul_add]
  map_smul' α P := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul,
      RingHom.id_apply]
    rw [intervalIntegral.integral_const_mul, mul_left_comm]

theorem cellLocalCoord_def (xMid dx0 x : ℝ) :
    cellLocalCoord xMid dx0 x = (x - xMid) / dx0 := rfl

theorem evalCellPoly_def (xMid dx0 : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    evalCellPoly xMid dx0 P x = P.eval (cellLocalCoord xMid dx0 x) := rfl

theorem polyScaledAvg_def (sL sR : ℝ) (P : Polynomial ℝ) :
    polyScaledAvg sL sR P = (sR - sL)⁻¹ * ∫ s in sL..sR, P.eval s := rfl

@[simp, grind =]
theorem cellLocalCoord_midpoint (xMid dx0 : ℝ) :
    cellLocalCoord xMid dx0 xMid = 0 := by
  simp [cellLocalCoord_def]

@[simp, grind =]
theorem cellLocalCoord_add_mul {dx0 : ℝ} (hdx0 : dx0 ≠ 0) (xMid s : ℝ) :
    cellLocalCoord xMid dx0 (xMid + dx0 * s) = s := by
  rw [cellLocalCoord_def, add_sub_cancel_left, mul_div_cancel_left₀ s hdx0]

@[simp, grind =]
theorem evalCellPoly_C (xMid dx0 c x : ℝ) :
    evalCellPoly xMid dx0 (Polynomial.C c) x = c := by
  simp [evalCellPoly_def]

@[simp, grind =]
theorem evalCellPoly_zero (xMid dx0 x : ℝ) :
    evalCellPoly xMid dx0 0 x = 0 := by
  simp [evalCellPoly_def]

@[simp, grind =]
theorem evalCellPoly_add (xMid dx0 : ℝ) (P Q : Polynomial ℝ) (x : ℝ) :
    evalCellPoly xMid dx0 (P + Q) x = evalCellPoly xMid dx0 P x + evalCellPoly xMid dx0 Q x := by
  simp [evalCellPoly_def]

@[simp, grind =]
theorem evalCellPoly_smul (xMid dx0 α : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    evalCellPoly xMid dx0 (α • P) x = α * evalCellPoly xMid dx0 P x := by
  simp [evalCellPoly_def, Polynomial.smul_eq_C_mul]

@[simp, grind =]
theorem evalCellPoly_add_mul {dx0 : ℝ} (hdx0 : dx0 ≠ 0) (xMid : ℝ) (P : Polynomial ℝ) (s : ℝ) :
    evalCellPoly xMid dx0 P (xMid + dx0 * s) = P.eval s := by
  rw [evalCellPoly_def, cellLocalCoord_add_mul hdx0]

/-- Physical-to-scaled cell-average change of variables: for `0 < dx0`, the physical average of
`evalCellPoly xMid dx0 P` over `[xMid + dx0 * sL, xMid + dx0 * sR]` of width `dx0 * (sR - sL)`
equals `polyScaledAvg sL sR P`. -/
theorem integral_evalCellPoly_div_eq_polyScaledAvg {dx0 : ℝ} (hdx0 : 0 < dx0)
    (xMid sL sR : ℝ) (P : Polynomial ℝ) :
    (dx0 * (sR - sL))⁻¹ *
        (∫ x in (xMid + dx0 * sL)..(xMid + dx0 * sR), evalCellPoly xMid dx0 P x) =
      polyScaledAvg sL sR P := by
  have hdx0_ne : dx0 ≠ 0 := ne_of_gt hdx0
  simp only [evalCellPoly_def, cellLocalCoord_def, polyScaledAvg_def]
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ P.eval (y / dx0)) xMid,
    add_sub_cancel_left, add_sub_cancel_left,
    intervalIntegral.integral_comp_div (fun s ↦ P.eval s) hdx0_ne,
    mul_div_cancel_left₀ sL hdx0_ne, mul_div_cancel_left₀ sR hdx0_ne, smul_eq_mul,
    mul_inv, mul_comm dx0⁻¹, mul_assoc, inv_mul_cancel_left₀ hdx0_ne]

/-- Closed-form scaled cell average of any quadratic polynomial $c + b s + a s^2$ over $[s_L, s_R]$
when $s_L < s_R$. -/
@[simp, grind =]
theorem polyScaledAvg_quadratic {sL sR : ℝ} (hs : sL < sR) (a b c : ℝ) :
    polyScaledAvg sL sR
        (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2) =
      c + b * (sL + sR) / 2 + a * (sL ^ 2 + sL * sR + sR ^ 2) / 3 := by
  have hsub : sR - sL ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  rw [polyScaledAvg_def]
  have hderiv : ∀ s ∈ Set.uIcc sL sR,
      HasDerivAt (fun t : ℝ ↦ c * t + b * (t ^ 2 / 2) + a * (t ^ 3 / 3))
        ((Polynomial.C c + Polynomial.C b * Polynomial.X +
          Polynomial.C a * Polynomial.X ^ 2).eval s) s := by
    intro s _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ b * (t ^ 2 / 2)) (b * s) s := by
      convert (((hasDerivAt_pow 2 s).div_const 2).const_mul b) using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ a * (t ^ 3 / 3)) (a * s ^ 2) s := by
      convert (((hasDerivAt_pow 3 s).div_const 3).const_mul a) using 1; ring
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable
      (fun s ↦ (Polynomial.C c + Polynomial.C b * Polynomial.X +
        Polynomial.C a * Polynomial.X ^ 2).eval s) MeasureTheory.volume sL sR :=
    (Polynomial.continuous _).intervalIntegrable sL sR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hsub]
  ring

/-- Closed-form scaled cell average of an affine polynomial $c + b s$ over $[s_L, s_R]$ when
$s_L < s_R$. -/
@[simp, grind =]
theorem polyScaledAvg_linear {sL sR : ℝ} (hs : sL < sR) (b c : ℝ) :
    polyScaledAvg sL sR (Polynomial.C c + Polynomial.C b * Polynomial.X) =
      c + b * (sL + sR) / 2 := by
  simpa using polyScaledAvg_quadratic hs 0 b c

/-- Closed-form scaled cell average of a constant polynomial $c$ over $[s_L, s_R]$ when
$s_L < s_R$. -/
@[simp, grind =]
theorem polyScaledAvg_C {sL sR : ℝ} (hs : sL < sR) (c : ℝ) :
    polyScaledAvg sL sR (Polynomial.C c) = c := by
  simpa using polyScaledAvg_linear hs 0 c

private lemma eq_C_add_C_mul_X_of_natDegree_le_one {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) :
    q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two {q : Polynomial ℝ}
    (hq : q.natDegree ≤ 2) :
    q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp [Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_X_pow]
  | n + 3 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma quadPoly_congr {c1 c2 b1 b2 a1 a2 : ℝ}
    (hc : c1 = c2) (hb : b1 = b2) (ha : a1 = a2) :
    Polynomial.C c1 + Polynomial.C b1 * Polynomial.X + Polynomial.C a1 * Polynomial.X ^ 2 =
      Polynomial.C c2 + Polynomial.C b2 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 := by
  rw [hc, hb, ha]

private lemma natDegree_C_add_C_mul_X_le_one (b c : ℝ) :
    (Polynomial.C c + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_C c ▸ Nat.zero_le 1) ?_
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private lemma natDegree_quad_le_two (a b c : ℝ) :
    (Polynomial.C c + Polynomial.C b * Polynomial.X +
      Polynomial.C a * Polynomial.X ^ 2).natDegree ≤ 2 := by
  refine Polynomial.natDegree_add_le_of_degree_le
    (le_trans (natDegree_C_add_C_mul_X_le_one b c) (by decide)) ?_
  exact le_trans Polynomial.natDegree_mul_le (by simp)

/-- Unique histopolation of degree-$\le 1$ polynomials on two adjacent non-degenerate intervals
$[s_0, s_1]$ and $[s_1, s_2]$ ($s_0 < s_1 < s_2$). -/
theorem eq_of_natDegree_le_one_of_polyScaledAvg_eq {s0 s1 s2 : ℝ} (h01 : s0 < s1) (h12 : s1 < s2)
    {p q : Polynomial ℝ} (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (h1 : polyScaledAvg s0 s1 p = polyScaledAvg s0 s1 q)
    (h2 : polyScaledAvg s1 s2 p = polyScaledAvg s1 s2 q) : p = q := by
  rw [eq_C_add_C_mul_X_of_natDegree_le_one hp, eq_C_add_C_mul_X_of_natDegree_le_one hq] at h1 h2 ⊢
  rw [polyScaledAvg_linear h01, polyScaledAvg_linear h01] at h1
  rw [polyScaledAvg_linear h12, polyScaledAvg_linear h12] at h2
  have hs02 : s2 - s0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans h01 h12))
  have hb : p.coeff 1 = q.coeff 1 := by
    have hmul : (p.coeff 1 - q.coeff 1) * (s2 - s0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs02)
  have hc : p.coeff 0 = q.coeff 0 := by rw [hb] at h1; linarith
  rw [hc, hb]

/-- Unique histopolation of degree-$\le 2$ polynomials on three adjacent non-degenerate intervals
$[s_0, s_1]$, $[s_1, s_2]$, and $[s_2, s_3]$ ($s_0 < s_1 < s_2 < s_3$). -/
theorem eq_of_natDegree_le_two_of_polyScaledAvg_eq {s0 s1 s2 s3 : ℝ}
    (h01 : s0 < s1) (h12 : s1 < s2) (h23 : s2 < s3)
    {p q : Polynomial ℝ} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (h1 : polyScaledAvg s0 s1 p = polyScaledAvg s0 s1 q)
    (h2 : polyScaledAvg s1 s2 p = polyScaledAvg s1 s2 q)
    (h3 : polyScaledAvg s2 s3 p = polyScaledAvg s2 s3 q) : p = q := by
  rw [eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two hp,
    eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two hq] at h1 h2 h3 ⊢
  rw [polyScaledAvg_quadratic h01, polyScaledAvg_quadratic h01] at h1
  rw [polyScaledAvg_quadratic h12, polyScaledAvg_quadratic h12] at h2
  rw [polyScaledAvg_quadratic h23, polyScaledAvg_quadratic h23] at h3
  set dc := p.coeff 0 - q.coeff 0
  set db := p.coeff 1 - q.coeff 1
  set da := p.coeff 2 - q.coeff 2
  have e1 : dc + db * (s0 + s1) / 2 + da * (s0 ^ 2 + s0 * s1 + s1 ^ 2) / 3 = 0 := by
    simp only [dc, db, da]; linarith
  have e2 : dc + db * (s1 + s2) / 2 + da * (s1 ^ 2 + s1 * s2 + s2 ^ 2) / 3 = 0 := by
    simp only [dc, db, da]; linarith
  have e3 : dc + db * (s2 + s3) / 2 + da * (s2 ^ 2 + s2 * s3 + s3 ^ 2) / 3 = 0 := by
    simp only [dc, db, da]; linarith
  have d12 : (s2 - s0) * (db / 2 + da * (s0 + s1 + s2) / 3) = 0 := by linear_combination e2 - e1
  have d23 : (s3 - s1) * (db / 2 + da * (s1 + s2 + s3) / 3) = 0 := by linear_combination e3 - e2
  have hs02 : s2 - s0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans h01 h12))
  have hs13 : s3 - s1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans h12 h23))
  have hs03 : s3 - s0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans (lt_trans h01 h12) h23))
  have f12 : db / 2 + da * (s0 + s1 + s2) / 3 = 0 := (mul_eq_zero.mp d12).resolve_left hs02
  have f23 : db / 2 + da * (s1 + s2 + s3) / 3 = 0 := (mul_eq_zero.mp d23).resolve_left hs13
  have fda : (s3 - s0) * (da / 3) = 0 := by linear_combination f23 - f12
  have hda : da = 0 := by have := (mul_eq_zero.mp fda).resolve_left hs03; linarith
  have hdb : db = 0 := by rw [hda] at f12; linarith
  have hdc : dc = 0 := by rw [hda, hdb] at e1; linarith
  rw [sub_eq_zero.mp hdc, sub_eq_zero.mp hdb, sub_eq_zero.mp hda]

end CellLocalCoordinate

/-! ### Repaired Third-Order Nonuniform WENO-AO3 Stencil Polynomials -/

section WENOAO3Stencils

/-- Central linear weight $\gamma = 9/10$ for third-order WENO-AO3 reconstruction. -/
noncomputable def wenoAO3Gamma : ℝ := 9 / 10

/-- Optimal linear weight vector `![9/10, 1/20, 1/20]` for the central, left-biased, and
right-biased WENO-AO3 stencils. -/
noncomputable def wenoAO3LinearWeights : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]

theorem wenoAO3Gamma_def : wenoAO3Gamma = 9 / 10 := rfl

theorem wenoAO3LinearWeights_def : wenoAO3LinearWeights = ![9 / 10, 1 / 20, 1 / 20] := rfl

/-- Every WENO-AO3 linear weight is strictly positive. -/
theorem wenoAO3LinearWeights_pos (k : Fin 3) : 0 < wenoAO3LinearWeights k := by
  fin_cases k <;> norm_num [wenoAO3LinearWeights_def]

/-- Every WENO-AO3 linear weight is nonnegative. -/
theorem wenoAO3LinearWeights_nonneg (k : Fin 3) : 0 ≤ wenoAO3LinearWeights k :=
  le_of_lt (wenoAO3LinearWeights_pos k)

/-- The WENO-AO3 linear weights sum to `1`. -/
@[simp, grind =]
theorem sum_wenoAO3LinearWeights : ∑ k : Fin 3, wenoAO3LinearWeights k = 1 := by
  simp only [wenoAO3LinearWeights_def, Fin.sum_univ_three]; norm_num

/-- Centered quadratic reconstruction polynomial $p_c(s) = c_c + b_c s + a_c s^2$ on
$\{I_{j-1}, I_j, I_{j+1}\}$ in terms of genuine cell averages `uM1, u0, uP1`. -/
noncomputable def wenoAO3CenterPoly (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) : Polynomial ℝ :=
  let D := (dxM1 + dx0) * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)
  let ac := 3 * dx0 ^ 2 *
    ((dx0 + dxP1) * uM1 - (dxM1 + 2 * dx0 + dxP1) * u0 + (dxM1 + dx0) * uP1) / D
  let bc := dx0 * (-(dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uM1 -
    (dxM1 - dxP1) * (2 * dxM1 + 3 * dx0 + 2 * dxP1) * u0 +
    (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uP1) / D
  let cc := (-dx0 ^ 2 * (dx0 + dxP1) * uM1 +
    (4 * dxM1 ^ 2 * (dx0 + dxP1) + dxM1 * (3 * dx0 + 2 * dxP1) ^ 2 +
      dx0 * (6 * dx0 ^ 2 + 9 * dx0 * dxP1 + 4 * dxP1 ^ 2)) * u0 -
    dx0 ^ 2 * (dxM1 + dx0) * uP1) / (4 * D)
  Polynomial.C cc + Polynomial.C bc * Polynomial.X + Polynomial.C ac * Polynomial.X ^ 2

/-- Left-biased linear reconstruction polynomial $p_l(s) = \bar{u}_j + a_l s$ on
$\{I_{j-1}, I_j\}$ in terms of genuine cell averages `uM1, u0`. -/
noncomputable def wenoAO3LeftPoly (dxM1 dx0 uM1 u0 : ℝ) : Polynomial ℝ :=
  Polynomial.C u0 + Polynomial.C (2 * dx0 * (u0 - uM1) / (dxM1 + dx0)) * Polynomial.X

/-- Right-biased linear reconstruction polynomial $p_r(s) = \bar{u}_j + a_r s$ on
$\{I_j, I_{j+1}\}$ in terms of genuine cell averages `u0, uP1`. -/
noncomputable def wenoAO3RightPoly (dx0 dxP1 u0 uP1 : ℝ) : Polynomial ℝ :=
  Polynomial.C u0 + Polynomial.C (2 * dx0 * (uP1 - u0) / (dx0 + dxP1)) * Polynomial.X

theorem wenoAO3CenterPoly_def (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1 =
      let D := (dxM1 + dx0) * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)
      let ac := 3 * dx0 ^ 2 *
        ((dx0 + dxP1) * uM1 - (dxM1 + 2 * dx0 + dxP1) * u0 + (dxM1 + dx0) * uP1) / D
      let bc := dx0 * (-(dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uM1 -
        (dxM1 - dxP1) * (2 * dxM1 + 3 * dx0 + 2 * dxP1) * u0 +
        (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uP1) / D
      let cc := (-dx0 ^ 2 * (dx0 + dxP1) * uM1 +
        (4 * dxM1 ^ 2 * (dx0 + dxP1) + dxM1 * (3 * dx0 + 2 * dxP1) ^ 2 +
          dx0 * (6 * dx0 ^ 2 + 9 * dx0 * dxP1 + 4 * dxP1 ^ 2)) * u0 -
        dx0 ^ 2 * (dxM1 + dx0) * uP1) / (4 * D)
      Polynomial.C cc + Polynomial.C bc * Polynomial.X +
        Polynomial.C ac * Polynomial.X ^ 2 := rfl

theorem wenoAO3LeftPoly_def (dxM1 dx0 uM1 u0 : ℝ) :
    wenoAO3LeftPoly dxM1 dx0 uM1 u0 =
      Polynomial.C u0 + Polynomial.C (2 * dx0 * (u0 - uM1) / (dxM1 + dx0)) * Polynomial.X := rfl

theorem wenoAO3RightPoly_def (dx0 dxP1 u0 uP1 : ℝ) :
    wenoAO3RightPoly dx0 dxP1 u0 uP1 =
      Polynomial.C u0 + Polynomial.C (2 * dx0 * (uP1 - u0) / (dx0 + dxP1)) * Polynomial.X := rfl

private lemma stencilIntervals_center {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) :
    -1 / 2 - dxM1 / dx0 < -1 / 2 ∧ (-1 / 2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 2 + dxP1 / dx0 := by
  have hL : 0 < dxM1 / dx0 := div_pos hM1 h0
  have hR : 0 < dxP1 / dx0 := div_pos hP1 h0
  exact ⟨by linarith, by norm_num, by linarith⟩

/-- Equivalence of `wenoAO3CenterPoly`, `wenoAO3LeftPoly`, and `wenoAO3RightPoly` with the
typo-repaired rational formulas evaluated at the $s$-scaled cell integrals
$\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$ on any positive mesh. -/
theorem wenoAO3Stencils_eq_repairedScaled {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (uM1 u0 uP1 : ℝ) :
    let uHatM1 := (dxM1 / dx0) * uM1
    let uHatP1 := (dxP1 / dx0) * uP1
    let den := dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)
    let ac := (3 * dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uHatM1 -
      3 * dxM1 * dx0 ^ 2 * dxP1 * (dxM1 + 2 * dx0 + dxP1) * u0 +
      3 * dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uHatP1) / den
    let bc := (-dx0 ^ 2 * dxP1 * (dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uHatM1 -
      dxM1 * dx0 * (dxM1 - dxP1) * dxP1 * (2 * dxM1 + 3 * dx0 + 2 * dxP1) * u0 +
      dxM1 * dx0 ^ 2 * (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uHatP1) / den
    let cc := (-dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uHatM1 +
      dxM1 * dxP1 * (4 * dxM1 ^ 2 * (dx0 + dxP1) + dxM1 * (3 * dx0 + 2 * dxP1) ^ 2 +
        dx0 * (6 * dx0 ^ 2 + 9 * dx0 * dxP1 + 4 * dxP1 ^ 2)) * u0 -
      dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uHatP1) / (4 * den)
    wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1 =
      Polynomial.C cc + Polynomial.C bc * Polynomial.X + Polynomial.C ac * Polynomial.X ^ 2 ∧
    wenoAO3LeftPoly dxM1 dx0 uM1 u0 = Polynomial.C u0 +
      Polynomial.C (2 * (-dx0 * uHatM1 * dx0 + dxM1 * u0 * dx0) /
        (dxM1 * (dxM1 + dx0))) * Polynomial.X ∧
    wenoAO3RightPoly dx0 dxP1 u0 uP1 = Polynomial.C u0 +
      Polynomial.C (2 * (-dxP1 * u0 * dx0 + dx0 * uHatP1 * dx0) /
        (dxP1 * (dxP1 + dx0))) * Polynomial.X := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [wenoAO3CenterPoly_def]
    exact quadPoly_congr (by field_simp) (by field_simp) (by field_simp)
  · rw [wenoAO3LeftPoly_def]
    exact congrArg (Polynomial.C u0 + · * Polynomial.X)
      (congrArg Polynomial.C (by field_simp; ring))
  · rw [wenoAO3RightPoly_def]
    have h6 : dxP1 + dx0 ≠ 0 := by linarith
    exact congrArg (Polynomial.C u0 + · * Polynomial.X)
      (congrArg Polynomial.C (by field_simp; ring))

@[simp, grind =]
theorem wenoAO3LeftPoly_const (dxM1 dx0 c : ℝ) :
    wenoAO3LeftPoly dxM1 dx0 c c = Polynomial.C c := by simp [wenoAO3LeftPoly_def]

@[simp, grind =]
theorem wenoAO3RightPoly_const (dx0 dxP1 c : ℝ) :
    wenoAO3RightPoly dx0 dxP1 c c = Polynomial.C c := by simp [wenoAO3RightPoly_def]

/-- Exact histopolation of `wenoAO3CenterPoly` across $\{I_{j-1}, I_j, I_{j+1}\}$. -/
theorem wenoAO3CenterPoly_cellAvgs {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (uM1 u0 uP1 : ℝ) :
    polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2)
        (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1) = uM1 ∧
      polyScaledAvg (-1 / 2) (1 / 2)
        (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1) = u0 ∧
      polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0)
        (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1) = uP1 := by
  obtain ⟨hsL, hsC, hsR⟩ := stencilIntervals_center hM1 h0 hP1
  rw [wenoAO3CenterPoly_def]; dsimp only
  rw [polyScaledAvg_quadratic hsL, polyScaledAvg_quadratic hsC, polyScaledAvg_quadratic hsR]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Exact histopolation of `wenoAO3LeftPoly` across $\{I_{j-1}, I_j\}$. -/
theorem wenoAO3LeftPoly_cellAvgs {dxM1 dx0 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (uM1 u0 : ℝ) :
    polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) (wenoAO3LeftPoly dxM1 dx0 uM1 u0) = uM1 ∧
      polyScaledAvg (-1 / 2) (1 / 2) (wenoAO3LeftPoly dxM1 dx0 uM1 u0) = u0 := by
  obtain ⟨hsL, hsC, _⟩ := stencilIntervals_center hM1 h0 one_pos
  have h2 : dx0 ≠ 0 := ne_of_gt h0
  have h4 : dxM1 + dx0 ≠ 0 := by linarith
  rw [wenoAO3LeftPoly_def, polyScaledAvg_linear hsL, polyScaledAvg_linear hsC]
  exact ⟨by field_simp; ring, by ring⟩

/-- Exact histopolation of `wenoAO3RightPoly` across $\{I_j, I_{j+1}\}$. -/
theorem wenoAO3RightPoly_cellAvgs {dx0 dxP1 : ℝ}
    (h0 : 0 < dx0) (hP1 : 0 < dxP1) (u0 uP1 : ℝ) :
    polyScaledAvg (-1 / 2) (1 / 2) (wenoAO3RightPoly dx0 dxP1 u0 uP1) = u0 ∧
      polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) (wenoAO3RightPoly dx0 dxP1 u0 uP1) = uP1 := by
  obtain ⟨_, hsC, hsR⟩ := stencilIntervals_center one_pos h0 hP1
  have h2 : dx0 ≠ 0 := ne_of_gt h0
  have h5 : dx0 + dxP1 ≠ 0 := by linarith
  rw [wenoAO3RightPoly_def, polyScaledAvg_linear hsC, polyScaledAvg_linear hsR]
  exact ⟨by ring, by field_simp; ring⟩

/-- Exact quadratic polynomial reproduction of `wenoAO3CenterPoly` from exact cell averages on any
positive nonuniform mesh. -/
theorem wenoAO3CenterPoly_reproduces_deg_le_two {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ 2) :
    wenoAO3CenterPoly dxM1 dx0 dxP1
        (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
        (polyScaledAvg (-1 / 2) (1 / 2) q)
        (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q) = q := by
  obtain ⟨hsL, hsC, hsR⟩ := stencilIntervals_center hM1 h0 hP1
  obtain ⟨hA1, hA2, hA3⟩ := wenoAO3CenterPoly_cellAvgs hM1 h0 hP1
    (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
    (polyScaledAvg (-1 / 2) (1 / 2) q)
    (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q)
  exact eq_of_natDegree_le_two_of_polyScaledAvg_eq hsL hsC hsR
    (natDegree_quad_le_two _ _ _) hq hA1 hA2 hA3

/-- Exact constant reproduction of `wenoAO3CenterPoly` on any positive nonuniform mesh. -/
theorem wenoAO3CenterPoly_const {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (c : ℝ) :
    wenoAO3CenterPoly dxM1 dx0 dxP1 c c c = Polynomial.C c := by
  obtain ⟨hsL, hsC, hsR⟩ := stencilIntervals_center hM1 h0 hP1
  have h := wenoAO3CenterPoly_reproduces_deg_le_two hM1 h0 hP1
    (Polynomial.natDegree_C c ▸ Nat.zero_le 2)
  rwa [polyScaledAvg_C hsL, polyScaledAvg_C hsC, polyScaledAvg_C hsR] at h

/-- Exact affine polynomial reproduction of `wenoAO3LeftPoly` from exact cell averages on any
positive nonuniform mesh. -/
theorem wenoAO3LeftPoly_reproduces_deg_le_one {dxM1 dx0 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) :
    wenoAO3LeftPoly dxM1 dx0
        (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
        (polyScaledAvg (-1 / 2) (1 / 2) q) = q := by
  obtain ⟨hsL, hsC, _⟩ := stencilIntervals_center hM1 h0 one_pos
  obtain ⟨hA1, hA2⟩ := wenoAO3LeftPoly_cellAvgs hM1 h0
    (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
    (polyScaledAvg (-1 / 2) (1 / 2) q)
  exact eq_of_natDegree_le_one_of_polyScaledAvg_eq hsL hsC
    (natDegree_C_add_C_mul_X_le_one _ _) hq hA1 hA2

/-- Exact affine polynomial reproduction of `wenoAO3RightPoly` from exact cell averages on any
positive nonuniform mesh. -/
theorem wenoAO3RightPoly_reproduces_deg_le_one {dx0 dxP1 : ℝ}
    (h0 : 0 < dx0) (hP1 : 0 < dxP1) {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) :
    wenoAO3RightPoly dx0 dxP1
        (polyScaledAvg (-1 / 2) (1 / 2) q)
        (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q) = q := by
  obtain ⟨_, hsC, hsR⟩ := stencilIntervals_center one_pos h0 hP1
  obtain ⟨hA1, hA2⟩ := wenoAO3RightPoly_cellAvgs h0 hP1
    (polyScaledAvg (-1 / 2) (1 / 2) q)
    (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q)
  exact eq_of_natDegree_le_one_of_polyScaledAvg_eq hsC hsR
    (natDegree_C_add_C_mul_X_le_one _ _) hq hA1 hA2

end WENOAO3Stencils

/-! ### Genuine 1D Jiang–Shu Smoothness Indicator and Closed-Form Indicators -/

section SmoothnessIndicators

/-- One-dimensional Jiang–Shu $L^2$ smoothness indicator of derivative order `r` over physical cell
$[x_{\mathrm{mid}} - \Delta x_0 / 2, x_{\mathrm{mid}} + \Delta x_0 / 2]$:
$$\beta_r(P) = \sum_{k=1}^{r} \Delta x_0^{2k-1}
  \int_{x_{\mathrm{mid}} - \Delta x_0 / 2}^{x_{\mathrm{mid}} + \Delta x_0 / 2}
  \left(\frac{d^k}{dx^k} P\!\left(\frac{x - x_{\mathrm{mid}}}{\Delta x_0}\right)\right)^2 dx.$$ -/
noncomputable def jiangShuSmoothness1D (dx0 xMid : ℝ) (r : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 r,
    dx0 ^ (2 * k - 1) *
      ∫ x in (xMid - dx0 / 2)..(xMid + dx0 / 2), (deriv^[k] (evalCellPoly xMid dx0 P) x) ^ 2

theorem jiangShuSmoothness1D_def (dx0 xMid : ℝ) (r : ℕ) (P : Polynomial ℝ) :
    jiangShuSmoothness1D dx0 xMid r P =
      ∑ k ∈ Finset.Icc 1 r,
        dx0 ^ (2 * k - 1) *
          ∫ x in (xMid - dx0 / 2)..(xMid + dx0 / 2),
            (deriv^[k] (evalCellPoly xMid dx0 P) x) ^ 2 := rfl

/-- The 1D Jiang–Shu smoothness indicator is nonnegative whenever `0 ≤ dx0`. -/
theorem jiangShuSmoothness1D_nonneg {dx0 : ℝ} (hdx0 : 0 ≤ dx0) (xMid : ℝ) (r : ℕ)
    (P : Polynomial ℝ) : 0 ≤ jiangShuSmoothness1D dx0 xMid r P := by
  rw [jiangShuSmoothness1D_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hdx0 _) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

private lemma hasDerivAt_cellLocalCoord (xMid dx0 x : ℝ) :
    HasDerivAt (cellLocalCoord xMid dx0) dx0⁻¹ x := by
  have hfun : cellLocalCoord xMid dx0 = fun y ↦ (y - xMid) / dx0 :=
    funext (cellLocalCoord_def xMid dx0)
  rw [hfun, ← one_div]
  exact ((hasDerivAt_id x).sub_const xMid).div_const dx0

private lemma hasDerivAt_evalCellPoly (xMid dx0 : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (evalCellPoly xMid dx0 P)
      (dx0⁻¹ * evalCellPoly xMid dx0 P.derivative x) x := by
  have hfun : evalCellPoly xMid dx0 P = fun y ↦ P.eval (cellLocalCoord xMid dx0 y) :=
    funext (evalCellPoly_def xMid dx0 P)
  rw [hfun, evalCellPoly_def, mul_comm]
  exact (P.hasDerivAt (cellLocalCoord xMid dx0 x)).comp x
    (hasDerivAt_cellLocalCoord xMid dx0 x)

private lemma deriv_iterate_evalCellPoly (k : ℕ) (xMid dx0 : ℝ) (P : Polynomial ℝ) :
    deriv^[k] (evalCellPoly xMid dx0 P) =
      fun x ↦ (dx0⁻¹) ^ k * evalCellPoly xMid dx0 (Polynomial.derivative^[k] P) x := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext x
    rw [deriv_const_mul _ (hasDerivAt_evalCellPoly xMid dx0 _ x).differentiableAt,
      (hasDerivAt_evalCellPoly xMid dx0 _ x).deriv]
    ring

/-- Scale-invariance reduction of `jiangShuSmoothness1D`: for `0 < dx0`, the physical smoothness
indicator equals the sum of scaled-interval averages of squared formal derivatives. -/
theorem jiangShuSmoothness1D_eq_sum_polyScaledAvg {dx0 : ℝ} (hdx0 : 0 < dx0) (xMid : ℝ)
    (r : ℕ) (P : Polynomial ℝ) :
    jiangShuSmoothness1D dx0 xMid r P =
      ∑ k ∈ Finset.Icc 1 r,
        polyScaledAvg (-1 / 2) (1 / 2) ((Polynomial.derivative^[k] P) ^ 2) := by
  rw [jiangShuSmoothness1D_def]
  have hdx0_ne : dx0 ≠ 0 := ne_of_gt hdx0
  have hL : xMid - dx0 / 2 = xMid + dx0 * (-1 / 2) := by ring
  have hR : xMid + dx0 / 2 = xMid + dx0 * (1 / 2) := by ring
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [deriv_iterate_evalCellPoly, hL, hR]
  have hfun : (fun x ↦ ((dx0⁻¹) ^ k * evalCellPoly xMid dx0 (Polynomial.derivative^[k] P) x) ^ 2) =
      fun x ↦ (dx0⁻¹) ^ (2 * k) * evalCellPoly xMid dx0 ((Polynomial.derivative^[k] P) ^ 2) x := by
    ext x; simp only [evalCellPoly_def, Polynomial.eval_pow]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hint := integral_evalCellPoly_div_eq_polyScaledAvg hdx0 xMid (-1 / 2) (1 / 2)
    ((Polynomial.derivative^[k] P) ^ 2)
  have hwidth : dx0 * ((1 / 2 : ℝ) - (-1 / 2)) = dx0 := by ring
  rw [hwidth] at hint
  have hint' : (∫ x in (xMid + dx0 * (-1 / 2))..(xMid + dx0 * (1 / 2)),
      evalCellPoly xMid dx0 ((Polynomial.derivative^[k] P) ^ 2) x) =
        dx0 * polyScaledAvg (-1 / 2) (1 / 2) ((Polynomial.derivative^[k] P) ^ 2) := by
    rw [← hint, mul_inv_cancel_left₀ hdx0_ne]
  rw [hint']
  have hpow : dx0 ^ (2 * k - 1) * dx0 = dx0 ^ (2 * k) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hexp : dx0 ^ (2 * k - 1) * ((dx0⁻¹) ^ (2 * k) * dx0) = 1 := by
    calc
      dx0 ^ (2 * k - 1) * ((dx0⁻¹) ^ (2 * k) * dx0)
        = (dx0 ^ (2 * k - 1) * dx0) * (dx0⁻¹) ^ (2 * k) := by ring
      _ = dx0 ^ (2 * k) * (dx0 ^ (2 * k))⁻¹ := by rw [hpow, inv_pow]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hdx0_ne)
  calc
    dx0 ^ (2 * k - 1) * ((dx0⁻¹) ^ (2 * k) *
        (dx0 * polyScaledAvg (-1 / 2) (1 / 2) ((Polynomial.derivative^[k] P) ^ 2)))
      = (dx0 ^ (2 * k - 1) * ((dx0⁻¹) ^ (2 * k) * dx0)) *
          polyScaledAvg (-1 / 2) (1 / 2) ((Polynomial.derivative^[k] P) ^ 2) := by ring
    _ = polyScaledAvg (-1 / 2) (1 / 2) ((Polynomial.derivative^[k] P) ^ 2) := by
        rw [hexp, one_mul]

/-- Exact closed-form evaluation of `jiangShuSmoothness1D` (`r = 1`) on $c + b s$ for `0 < dx0`. -/
theorem jiangShuSmoothness1D_linear_eq {dx0 : ℝ} (hdx0 : 0 < dx0) (xMid b c : ℝ) :
    jiangShuSmoothness1D dx0 xMid 1 (Polynomial.C c + Polynomial.C b * Polynomial.X) = b ^ 2 := by
  rw [jiangShuSmoothness1D_eq_sum_polyScaledAvg hdx0]
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [hIcc, Finset.sum_singleton, Function.iterate_one]
  have hd : Polynomial.derivative (Polynomial.C c + Polynomial.C b * Polynomial.X) =
      Polynomial.C b := by simp
  rw [hd, ← Polynomial.C_pow, polyScaledAvg_C (by norm_num : (-1 / 2 : ℝ) < 1 / 2)]

/-- Exact closed-form evaluation of `jiangShuSmoothness1D` (`r = 2`) on $c + b s + a s^2$ for
`0 < dx0`: $\beta_2(c + b s + a s^2) = b^2 + \frac{13}{3} a^2$. -/
theorem jiangShuSmoothness1D_quadratic_eq {dx0 : ℝ} (hdx0 : 0 < dx0) (xMid a b c : ℝ) :
    jiangShuSmoothness1D dx0 xMid 2
        (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2) =
      b ^ 2 + (13 / 3 : ℝ) * a ^ 2 := by
  rw [jiangShuSmoothness1D_eq_sum_polyScaledAvg hdx0]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  set P := Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2
  have hd1 : Polynomial.derivative P =
      Polynomial.C b + Polynomial.C (2 * a) * Polynomial.X := by
    calc
      Polynomial.derivative P
        = Polynomial.C b + Polynomial.C a * ((1 + 1) * Polynomial.X) := by simp [P]
      _ = Polynomial.C b + Polynomial.C (2 * a) * Polynomial.X := by
          rw [show (1 + 1 : Polynomial ℝ) = Polynomial.C 2 from
            by rw [← map_one Polynomial.C, ← map_add, one_add_one_eq_two],
            ← mul_assoc, ← map_mul, mul_comm a 2]
  have hd1_sq : (Polynomial.derivative P) ^ 2 =
      Polynomial.C (b ^ 2) + Polynomial.C (4 * a * b) * Polynomial.X +
        Polynomial.C (4 * a ^ 2) * Polynomial.X ^ 2 := by
    rw [hd1]
    calc
      (Polynomial.C b + Polynomial.C (2 * a) * Polynomial.X) ^ 2
        = Polynomial.C b ^ 2 + Polynomial.C 2 * Polynomial.C (2 * a) * Polynomial.C b *
            Polynomial.X + Polynomial.C (2 * a) ^ 2 * Polynomial.X ^ 2 := by
          simp only [map_ofNat]; ring
      _ = Polynomial.C (b ^ 2) + Polynomial.C (4 * a * b) * Polynomial.X +
            Polynomial.C (4 * a ^ 2) * Polynomial.X ^ 2 := by
          simp only [← map_pow, ← map_mul]
          exact quadPoly_congr rfl (by ring) (by ring)
  have hd2 : (Polynomial.derivative^[2] P) ^ 2 = Polynomial.C (4 * a ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1]
    have h2a : Polynomial.derivative (Polynomial.C b + Polynomial.C (2 * a) * Polynomial.X) =
        Polynomial.C (2 * a) := by simp
    rw [h2a, ← Polynomial.C_pow]; congr 1; ring
  have hs : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  rw [Function.iterate_one, hd1_sq, hd2, polyScaledAvg_quadratic hs, polyScaledAvg_C hs]
  ring

/-- Repaired closed-form smoothness indicator $\beta_c$ for the centered quadratic WENO-AO3 stencil
on $\{I_{j-1}, I_j, I_{j+1}\}$ in terms of genuine cell averages `uM1, u0, uP1`. -/
noncomputable def wenoAO3BetaC (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) : ℝ :=
  (39 * dx0 ^ 4 *
      ((dx0 + dxP1) * uM1 - (dxM1 + 2 * dx0 + dxP1) * u0 + (dxM1 + dx0) * uP1) ^ 2 +
    dx0 ^ 2 *
      ((dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uM1 +
        (dxM1 - dxP1) * (2 * dxM1 + 3 * dx0 + 2 * dxP1) * u0 -
        (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uP1) ^ 2) /
    ((dxM1 + dx0) * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)) ^ 2

/-- Repaired closed-form smoothness indicator $\beta_l$ for the left linear WENO-AO3 stencil. -/
noncomputable def wenoAO3BetaL (dxM1 dx0 uM1 u0 : ℝ) : ℝ :=
  4 * dx0 ^ 2 * (u0 - uM1) ^ 2 / (dxM1 + dx0) ^ 2

/-- Repaired closed-form smoothness indicator $\beta_r$ for the right linear WENO-AO3 stencil. -/
noncomputable def wenoAO3BetaR (dx0 dxP1 u0 uP1 : ℝ) : ℝ :=
  4 * dx0 ^ 2 * (uP1 - u0) ^ 2 / (dx0 + dxP1) ^ 2

theorem wenoAO3BetaC_def (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1 =
      (39 * dx0 ^ 4 *
          ((dx0 + dxP1) * uM1 - (dxM1 + 2 * dx0 + dxP1) * u0 + (dxM1 + dx0) * uP1) ^ 2 +
        dx0 ^ 2 *
          ((dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uM1 +
            (dxM1 - dxP1) * (2 * dxM1 + 3 * dx0 + 2 * dxP1) * u0 -
            (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uP1) ^ 2) /
        ((dxM1 + dx0) * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)) ^ 2 := rfl

theorem wenoAO3BetaL_def (dxM1 dx0 uM1 u0 : ℝ) :
    wenoAO3BetaL dxM1 dx0 uM1 u0 = 4 * dx0 ^ 2 * (u0 - uM1) ^ 2 / (dxM1 + dx0) ^ 2 := rfl

theorem wenoAO3BetaR_def (dx0 dxP1 u0 uP1 : ℝ) :
    wenoAO3BetaR dx0 dxP1 u0 uP1 = 4 * dx0 ^ 2 * (uP1 - u0) ^ 2 / (dx0 + dxP1) ^ 2 := rfl

/-- Equivalence of `wenoAO3BetaC`, `wenoAO3BetaL`, and `wenoAO3BetaR` with the typo-repaired
smoothness-indicator formulas evaluated at $\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$. -/
theorem wenoAO3Betas_eq_repairedScaled {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (uM1 u0 uP1 : ℝ) :
    let uHatM1 := (dxM1 / dx0) * uM1
    let uHatP1 := (dxP1 / dx0) * uP1
    let den := dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)
    wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1 =
      (39 * dx0 ^ 4 *
          (-dxM1 * dxP1 * (dxM1 + dxP1) * u0 + dx0 ^ 2 * (dxP1 * uHatM1 + dxM1 * uHatP1) +
            dx0 * (dxP1 ^ 2 * uHatM1 - 2 * dxM1 * dxP1 * u0 + dxM1 ^ 2 * uHatP1)) ^ 2 +
        dx0 ^ 2 *
          (2 * dxM1 * dxP1 * (dxM1 ^ 2 - dxP1 ^ 2) * u0 +
            dx0 ^ 3 * (dxP1 * uHatM1 - dxM1 * uHatP1) +
            3 * dx0 ^ 2 * (dxP1 ^ 2 * uHatM1 - dxM1 ^ 2 * uHatP1) +
            dx0 * (2 * dxP1 ^ 3 * uHatM1 + 3 * dxM1 ^ 2 * dxP1 * u0 -
              3 * dxM1 * dxP1 ^ 2 * u0 - 2 * dxM1 ^ 3 * uHatP1)) ^ 2) / den ^ 2 ∧
    wenoAO3BetaL dxM1 dx0 uM1 u0 =
      4 * (-dx0 * uHatM1 * dx0 + dxM1 * u0 * dx0) ^ 2 / (dxM1 * (dxM1 + dx0)) ^ 2 ∧
    wenoAO3BetaR dx0 dxP1 u0 uP1 =
      4 * (-dxP1 * u0 * dx0 + dx0 * uHatP1 * dx0) ^ 2 / (dxP1 * (dxP1 + dx0)) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [wenoAO3BetaC_def]; field_simp; ring
  · rw [wenoAO3BetaL_def]; field_simp; ring
  · rw [wenoAO3BetaR_def]; field_simp; ring

/-- `wenoAO3BetaC` equals the 1D Jiang–Shu smoothness indicator of `wenoAO3CenterPoly` for
`0 < dx0`. -/
theorem wenoAO3BetaC_eq_jiangShuSmoothness1D (dxM1 : ℝ) {dx0 : ℝ} (h0 : 0 < dx0)
    (dxP1 xMid uM1 u0 uP1 : ℝ) :
    wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1 =
      jiangShuSmoothness1D dx0 xMid 2 (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1) := by
  rw [wenoAO3CenterPoly_def]; dsimp only
  rw [jiangShuSmoothness1D_quadratic_eq h0, wenoAO3BetaC_def]
  simp only [div_pow]; ring

/-- `wenoAO3BetaL` equals the 1D Jiang–Shu smoothness indicator of `wenoAO3LeftPoly` for
`0 < dx0`. -/
theorem wenoAO3BetaL_eq_jiangShuSmoothness1D (dxM1 : ℝ) {dx0 : ℝ} (h0 : 0 < dx0)
    (xMid uM1 u0 : ℝ) :
    wenoAO3BetaL dxM1 dx0 uM1 u0 =
      jiangShuSmoothness1D dx0 xMid 1 (wenoAO3LeftPoly dxM1 dx0 uM1 u0) := by
  rw [wenoAO3LeftPoly_def, jiangShuSmoothness1D_linear_eq h0, wenoAO3BetaL_def, div_pow]; ring

/-- `wenoAO3BetaR` equals the 1D Jiang–Shu smoothness indicator of `wenoAO3RightPoly` for
`0 < dx0`. -/
theorem wenoAO3BetaR_eq_jiangShuSmoothness1D {dx0 : ℝ} (h0 : 0 < dx0)
    (dxP1 xMid u0 uP1 : ℝ) :
    wenoAO3BetaR dx0 dxP1 u0 uP1 =
      jiangShuSmoothness1D dx0 xMid 1 (wenoAO3RightPoly dx0 dxP1 u0 uP1) := by
  rw [wenoAO3RightPoly_def, jiangShuSmoothness1D_linear_eq h0, wenoAO3BetaR_def, div_pow]; ring

/-- Nonnegativity of `wenoAO3BetaC`, `wenoAO3BetaL`, and `wenoAO3BetaR`. -/
theorem wenoAO3BetaC_nonneg (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    0 ≤ wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1 := by rw [wenoAO3BetaC_def]; positivity

/-- Nonnegativity of `wenoAO3BetaL`. -/
theorem wenoAO3BetaL_nonneg (dxM1 dx0 uM1 u0 : ℝ) :
    0 ≤ wenoAO3BetaL dxM1 dx0 uM1 u0 := by rw [wenoAO3BetaL_def]; positivity

/-- Nonnegativity of `wenoAO3BetaR`. -/
theorem wenoAO3BetaR_nonneg (dx0 dxP1 u0 uP1 : ℝ) :
    0 ≤ wenoAO3BetaR dx0 dxP1 u0 uP1 := by rw [wenoAO3BetaR_def]; positivity

@[simp, grind =]
theorem wenoAO3BetaC_const (dxM1 dx0 dxP1 c : ℝ) :
    wenoAO3BetaC dxM1 dx0 dxP1 c c c = 0 := by rw [wenoAO3BetaC_def]; ring

@[simp, grind =]
theorem wenoAO3BetaL_const (dxM1 dx0 c : ℝ) :
    wenoAO3BetaL dxM1 dx0 c c = 0 := by simp [wenoAO3BetaL_def]

@[simp, grind =]
theorem wenoAO3BetaR_const (dx0 dxP1 c : ℝ) :
    wenoAO3BetaR dx0 dxP1 c c = 0 := by simp [wenoAO3BetaR_def]

end SmoothnessIndicators

/-! ### Normalized WENO-AO3 Nonlinear Weights and Layer 3 `cwenoRecon` Bridge -/

section WENOAO3Recon

/-- Global WENO-AO3 oscillation difference indicator
$\tau = (|\beta_c - \beta_l| + |\beta_c - \beta_r|) / 2$. -/
noncomputable def wenoAO3Tau (βc βl βr : ℝ) : ℝ :=
  (|βc - βl| + |βc - βr|) / 2

/-- Default WENO-AO3 denominator regularization parameter $\varepsilon = 10^{-8}$. -/
noncomputable def wenoAO3DefaultEps : ℝ := (10 : ℝ) ^ (-8 : ℤ)

/-- Unnormalized WENO-AO3 nonlinear weight
$\tilde{w}_k = \gamma_k (1 + \tau^2 / (\beta_k + \varepsilon)^2)$. -/
noncomputable def wenoAO3RawWeight (ε τ γk βk : ℝ) : ℝ :=
  γk * (1 + τ ^ 2 / (βk + ε) ^ 2)

/-- Normalized WENO-AO3 nonlinear weight forming a partition of unity across the three stencils. -/
noncomputable def wenoAO3Weight (ε τ : ℝ) (β : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  wenoAO3RawWeight ε τ (wenoAO3LinearWeights k) (β k) /
    ∑ l : Fin 3, wenoAO3RawWeight ε τ (wenoAO3LinearWeights l) (β l)

/-- Repaired third-order nonuniform WENO-AO3 reconstruction polynomial
$$P(s) = \frac{\omega_c}{\gamma}\bigl(p_c(s) - \gamma_l p_l(s) - \gamma_r p_r(s)\bigr)
  + \omega_l p_l(s) + \omega_r p_r(s)$$
using normalized nonlinear weights $\omega_c, \omega_l, \omega_r$. -/
noncomputable def wenoAO3ReconPoly (ε dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) : Polynomial ℝ :=
  let βc := wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1; let βl := wenoAO3BetaL dxM1 dx0 uM1 u0
  let βr := wenoAO3BetaR dx0 dxP1 u0 uP1; let τ := wenoAO3Tau βc βl βr
  let β : Fin 3 → ℝ := ![βc, βl, βr]; let pc := wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1
  let pl := wenoAO3LeftPoly dxM1 dx0 uM1 u0; let pr := wenoAO3RightPoly dx0 dxP1 u0 uP1
  (wenoAO3Weight ε τ β 0 / wenoAO3Gamma) •
      (pc - ((1 - wenoAO3Gamma) / 2) • pl - ((1 - wenoAO3Gamma) / 2) • pr) +
    wenoAO3Weight ε τ β 1 • pl + wenoAO3Weight ε τ β 2 • pr

theorem wenoAO3Tau_def (βc βl βr : ℝ) : wenoAO3Tau βc βl βr = (|βc - βl| + |βc - βr|) / 2 := rfl

theorem wenoAO3DefaultEps_def : wenoAO3DefaultEps = (10 : ℝ) ^ (-8 : ℤ) := rfl

theorem wenoAO3RawWeight_def (ε τ γk βk : ℝ) :
    wenoAO3RawWeight ε τ γk βk = γk * (1 + τ ^ 2 / (βk + ε) ^ 2) := rfl

theorem wenoAO3Weight_def (ε τ : ℝ) (β : Fin 3 → ℝ) (k : Fin 3) :
    wenoAO3Weight ε τ β k = wenoAO3RawWeight ε τ (wenoAO3LinearWeights k) (β k) /
      ∑ l : Fin 3, wenoAO3RawWeight ε τ (wenoAO3LinearWeights l) (β l) := rfl

theorem wenoAO3ReconPoly_def (ε dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    wenoAO3ReconPoly ε dxM1 dx0 dxP1 uM1 u0 uP1 =
      let βc := wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1; let βl := wenoAO3BetaL dxM1 dx0 uM1 u0
      let βr := wenoAO3BetaR dx0 dxP1 u0 uP1; let τ := wenoAO3Tau βc βl βr
      let β : Fin 3 → ℝ := ![βc, βl, βr]; let pc := wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1
      let pl := wenoAO3LeftPoly dxM1 dx0 uM1 u0; let pr := wenoAO3RightPoly dx0 dxP1 u0 uP1
      (wenoAO3Weight ε τ β 0 / wenoAO3Gamma) •
          (pc - ((1 - wenoAO3Gamma) / 2) • pl - ((1 - wenoAO3Gamma) / 2) • pr) +
        wenoAO3Weight ε τ β 1 • pl + wenoAO3Weight ε τ β 2 • pr := rfl

/-- Strict positivity of the default regularization parameter $\varepsilon = 10^{-8}$. -/
theorem wenoAO3DefaultEps_pos : 0 < wenoAO3DefaultEps := by
  rw [wenoAO3DefaultEps_def]; positivity

/-- Nonnegativity of `wenoAO3Tau`. -/
theorem wenoAO3Tau_nonneg (βc βl βr : ℝ) : 0 ≤ wenoAO3Tau βc βl βr := by
  rw [wenoAO3Tau_def]; positivity

@[simp, grind =]
theorem wenoAO3Tau_self (β : ℝ) : wenoAO3Tau β β β = 0 := by
  simp [wenoAO3Tau_def]

/-- Exact bridge between `wenoAO3Weight` and Layer 3 `wenoZWeight` via
$(\beta_k + \varepsilon)^2 = \varepsilon^2 + (\beta_k^2 + 2\varepsilon\beta_k)$. -/
theorem wenoAO3Weight_eq_wenoZWeight (ε τ : ℝ) (β : Fin 3 → ℝ) (k : Fin 3) :
    wenoAO3Weight ε τ β k =
      wenoZWeight (ε ^ 2) (τ ^ 2) wenoAO3LinearWeights
        (fun l ↦ (β l) ^ 2 + 2 * ε * β l) k := by
  have hraw : ∀ l : Fin 3,
      wenoAO3RawWeight ε τ (wenoAO3LinearWeights l) (β l) =
        wenoZRawWeight (ε ^ 2) (τ ^ 2) wenoAO3LinearWeights
          (fun j ↦ (β j) ^ 2 + 2 * ε * β j) l := fun l ↦ by
    rw [wenoAO3RawWeight_def, wenoZRawWeight_def]; congr 2; ring_nf
  rw [wenoAO3Weight_def, wenoZWeight_def]
  simp only [hraw]

/-- Exact bridge between `wenoAO3ReconPoly` and Layer 3 `cwenoRecon` on `Polynomial ℝ`. -/
theorem wenoAO3ReconPoly_eq_cwenoRecon (ε dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    let βc := wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1
    let βl := wenoAO3BetaL dxM1 dx0 uM1 u0
    let βr := wenoAO3BetaR dx0 dxP1 u0 uP1
    let τ := wenoAO3Tau βc βl βr
    wenoAO3ReconPoly ε dxM1 dx0 dxP1 uM1 u0 uP1 =
      cwenoRecon (ε ^ 2) (τ ^ 2) wenoAO3LinearWeights
        ![βc ^ 2 + 2 * ε * βc, βl ^ 2 + 2 * ε * βl, βr ^ 2 + 2 * ε * βr]
        (wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1)
        ![wenoAO3LeftPoly dxM1 dx0 uM1 u0, wenoAO3RightPoly dx0 dxP1 u0 uP1] := by
  dsimp only
  set βc := wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1
  set βl := wenoAO3BetaL dxM1 dx0 uM1 u0
  set βr := wenoAO3BetaR dx0 dxP1 u0 uP1
  set τ := wenoAO3Tau βc βl βr
  set β : Fin 3 → ℝ := ![βc, βl, βr]
  have hsi : (fun l : Fin 3 ↦ (β l) ^ 2 + 2 * ε * β l) =
      ![βc ^ 2 + 2 * ε * βc, βl ^ 2 + 2 * ε * βl, βr ^ 2 + 2 * ε * βr] := by
    ext l; fin_cases l <;> rfl
  set pc := wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1
  set pl := wenoAO3LeftPoly dxM1 dx0 uM1 u0
  set pr := wenoAO3RightPoly dx0 dxP1 u0 uP1
  have hs1 : cwenoStencils wenoAO3LinearWeights pc ![pl, pr] 1 = pl :=
    cwenoStencils_succ wenoAO3LinearWeights pc ![pl, pr] 0
  have hs2 : cwenoStencils wenoAO3LinearWeights pc ![pl, pr] 2 = pr :=
    cwenoStencils_succ wenoAO3LinearWeights pc ![pl, pr] 1
  have hl0 : wenoAO3LinearWeights 0 = 9 / 10 := rfl
  have hl1 : wenoAO3LinearWeights (Fin.succ (0 : Fin 2)) = 1 / 20 := rfl
  have hl2 : wenoAO3LinearWeights (Fin.succ (1 : Fin 2)) = 1 / 20 := rfl
  rw [wenoAO3ReconPoly_def, cwenoRecon_def, wenoZBlend_def, Fin.sum_univ_three,
    cwenoStencils_zero, hs1, hs2, cwenoCentral_def, Fin.sum_univ_two, hl0, hl1, hl2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, wenoAO3Gamma_def]
  have hw0 := wenoAO3Weight_eq_wenoZWeight ε τ β 0
  have hw1 := wenoAO3Weight_eq_wenoZWeight ε τ β 1
  have hw2 := wenoAO3Weight_eq_wenoZWeight ε τ β 2
  rw [hsi] at hw0 hw1 hw2
  change (wenoAO3Weight ε τ β 0 / (9 / 10 : ℝ)) • _ +
      wenoAO3Weight ε τ β 1 • _ + wenoAO3Weight ε τ β 2 • _ = _
  rw [hw0, hw1, hw2]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  ring

/-- Strict positivity of every normalized WENO-AO3 weight for `0 < ε` and `0 ≤ β l`. -/
theorem wenoAO3Weight_pos {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {β : Fin 3 → ℝ}
    (hβ : ∀ l, 0 ≤ β l) (k : Fin 3) :
    0 < wenoAO3Weight ε τ β k := by
  rw [wenoAO3Weight_eq_wenoZWeight]
  exact wenoZWeight_pos wenoAO3LinearWeights_nonneg (wenoAO3LinearWeights_pos k)
    (sq_nonneg τ) (sq_pos_of_pos hε) (fun l ↦ by have := hβ l; positivity)

/-- Partition of unity for the normalized WENO-AO3 weights when `0 < ε` and `0 ≤ β l`. -/
theorem sum_wenoAO3Weight_eq_one {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {β : Fin 3 → ℝ}
    (hβ : ∀ l, 0 ≤ β l) :
    ∑ k : Fin 3, wenoAO3Weight ε τ β k = 1 := by
  simp only [wenoAO3Weight_eq_wenoZWeight]
  exact sum_wenoZWeight_eq_one wenoAO3LinearWeights_nonneg
    (by rw [sum_wenoAO3LinearWeights]; norm_num)
    (sq_nonneg τ) (sq_pos_of_pos hε) (fun l ↦ by have := hβ l; positivity)

/-- Unconditional center cell-average conservation on $I_j$ for `wenoAO3ReconPoly`. -/
theorem wenoAO3ReconPoly_cellAvg_center {ε dxM1 dx0 dxP1 : ℝ}
    (hε : 0 < ε) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (uM1 u0 uP1 : ℝ) :
    polyScaledAvg (-1 / 2) (1 / 2) (wenoAO3ReconPoly ε dxM1 dx0 dxP1 uM1 u0 uP1) = u0 := by
  rw [wenoAO3ReconPoly_eq_cwenoRecon]
  set βc := wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1
  set βl := wenoAO3BetaL dxM1 dx0 uM1 u0
  set βr := wenoAO3BetaR dx0 dxP1 u0 uP1
  have hsi : ∀ l : Fin 3, 0 ≤
      (![βc ^ 2 + 2 * ε * βc, βl ^ 2 + 2 * ε * βl, βr ^ 2 + 2 * ε * βr] : Fin 3 → ℝ) l := by
    intro l; fin_cases l
    · have : 0 ≤ βc := wenoAO3BetaC_nonneg dxM1 dx0 dxP1 uM1 u0 uP1; dsimp; positivity
    · have : 0 ≤ βl := wenoAO3BetaL_nonneg dxM1 dx0 uM1 u0; dsimp; positivity
    · have : 0 ≤ βr := wenoAO3BetaR_nonneg dx0 dxP1 u0 uP1; dsimp; positivity
  refine cwenoRecon_map_linear (polyScaledAvg (-1 / 2) (1 / 2))
    wenoAO3LinearWeights_nonneg sum_wenoAO3LinearWeights
    (ne_of_gt (wenoAO3LinearWeights_pos 0)) (sq_nonneg _) (sq_pos_of_pos hε) hsi
    (wenoAO3CenterPoly_cellAvgs hM1 h0 hP1 uM1 u0 uP1).2.1 ?_
  intro k; fin_cases k
  · exact (wenoAO3LeftPoly_cellAvgs hM1 h0 uM1 u0).2
  · exact (wenoAO3RightPoly_cellAvgs h0 hP1 u0 uP1).1

/-- Exact recovery of `wenoAO3CenterPoly` whenever `wenoAO3Tau` vanishes. -/
theorem wenoAO3ReconPoly_eq_center_of_tau_zero (ε dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ)
    (hτ : wenoAO3Tau (wenoAO3BetaC dxM1 dx0 dxP1 uM1 u0 uP1)
      (wenoAO3BetaL dxM1 dx0 uM1 u0) (wenoAO3BetaR dx0 dxP1 u0 uP1) = 0) :
    wenoAO3ReconPoly ε dxM1 dx0 dxP1 uM1 u0 uP1 =
      wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1 := by
  rw [wenoAO3ReconPoly_eq_cwenoRecon, hτ, zero_pow (by decide : 2 ≠ 0)]
  exact cwenoRecon_eq_pOpt_of_tau_zero sum_wenoAO3LinearWeights
    (ne_of_gt (wenoAO3LinearWeights_pos 0)) _ _

/-- Exact constant-state reproduction of the full nonlinear WENO-AO3 reconstruction on any
positive nonuniform mesh. -/
theorem wenoAO3ReconPoly_const (ε : ℝ) {dxM1 dx0 dxP1 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (c : ℝ) :
    wenoAO3ReconPoly ε dxM1 dx0 dxP1 c c c = Polynomial.C c := by
  rw [wenoAO3ReconPoly_eq_center_of_tau_zero, wenoAO3CenterPoly_const hM1 h0 hP1]
  simp

end WENOAO3Recon

/-! ### Repaired Third-Order Nonuniform ENO3 Reconstruction -/

section ENO3Recon

/-- First-order divided difference $(u_A - u_B) / (x_A - x_B)$ between cell midpoints. -/
noncomputable def enoDivDiff1 (xA xB uA uB : ℝ) : ℝ :=
  (uA - uB) / (xA - xB)

/-- Second-order divided difference across three cell midpoints `xA, xB, xC`. -/
noncomputable def enoDivDiff2 (xA xB xC uA uB uC : ℝ) : ℝ :=
  (enoDivDiff1 xA xB uA uB - enoDivDiff1 xB xC uB uC) / (xA - xC)

theorem enoDivDiff1_def (xA xB uA uB : ℝ) :
    enoDivDiff1 xA xB uA uB = (uA - uB) / (xA - xB) := rfl

theorem enoDivDiff2_def (xA xB xC uA uB uC : ℝ) :
    enoDivDiff2 xA xB xC uA uB uC =
      (enoDivDiff1 xA xB uA uB - enoDivDiff1 xB xC uB uC) / (xA - xC) := rfl

@[simp, grind =]
theorem enoDivDiff1_const (xA xB c : ℝ) : enoDivDiff1 xA xB c c = 0 := by
  simp [enoDivDiff1_def]

@[simp, grind =]
theorem enoDivDiff2_const (xA xB xC c : ℝ) : enoDivDiff2 xA xB xC c c c = 0 := by
  simp [enoDivDiff2_def]

@[simp, grind =]
theorem enoDivDiff1_add_right (xA xB t uA uB : ℝ) :
    enoDivDiff1 (xA + t) (xB + t) uA uB = enoDivDiff1 xA xB uA uB := by
  simp [enoDivDiff1_def, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem enoDivDiff2_add_right (xA xB xC t uA uB uC : ℝ) :
    enoDivDiff2 (xA + t) (xB + t) (xC + t) uA uB uC = enoDivDiff2 xA xB xC uA uB uC := by
  simp [enoDivDiff2_def, add_sub_add_right_eq_sub]

/-- Repaired quadratic reconstruction polynomial on the left ENO3 stencil
$\{I_{j-2}, I_{j-1}, I_j\}$ in terms of genuine cell averages `uM2, uM1, u0`. -/
noncomputable def eno3LeftPoly (dxM2 dxM1 dx0 uM2 uM1 u0 : ℝ) : Polynomial ℝ :=
  let D := (dxM2 + dxM1) * (dxM1 + dx0) * (dxM2 + dxM1 + dx0)
  let a := 3 * dx0 ^ 2 *
    ((dxM1 + dx0) * uM2 - (dxM2 + 2 * dxM1 + dx0) * uM1 + (dxM2 + dxM1) * u0) / D
  let b := dx0 * ((2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uM2 -
    (2 * dxM2 ^ 2 + 6 * dxM1 ^ 2 + 6 * dxM1 * dx0 + dx0 ^ 2 +
      3 * dxM2 * (2 * dxM1 + dx0)) * uM1 +
    (dxM2 + dxM1) * (2 * dxM2 + 4 * dxM1 + 3 * dx0) * u0) / D
  let c := (-dx0 ^ 2 * (dxM1 + dx0) * uM2 + dx0 ^ 2 * (dxM2 + 2 * dxM1 + dx0) * uM1 +
    (4 * dxM2 ^ 2 * (dxM1 + dx0) + dxM1 * (4 * dxM1 ^ 2 + 8 * dxM1 * dx0 + 3 * dx0 ^ 2) +
      dxM2 * (8 * dxM1 ^ 2 + 12 * dxM1 * dx0 + 3 * dx0 ^ 2)) * u0) / (4 * D)
  Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2

/-- Repaired quadratic reconstruction polynomial on the right ENO3 stencil
$\{I_j, I_{j+1}, I_{j+2}\}$ in terms of genuine cell averages `u0, uP1, uP2`. -/
noncomputable def eno3RightPoly (dx0 dxP1 dxP2 u0 uP1 uP2 : ℝ) : Polynomial ℝ :=
  let D := (dx0 + dxP1) * (dxP1 + dxP2) * (dx0 + dxP1 + dxP2)
  let a := 3 * dx0 ^ 2 *
    ((dxP1 + dxP2) * u0 - (dx0 + 2 * dxP1 + dxP2) * uP1 + (dx0 + dxP1) * uP2) / D
  let b := dx0 * (-(dxP1 + dxP2) * (3 * dx0 + 4 * dxP1 + 2 * dxP2) * u0 +
    (dx0 ^ 2 + 6 * dx0 * dxP1 + 6 * dxP1 ^ 2 + 3 * dx0 * dxP2 +
      6 * dxP1 * dxP2 + 2 * dxP2 ^ 2) * uP1 -
    (dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uP2) / D
  let c := ((dxP1 + dxP2) * (3 * dx0 ^ 2 + 4 * dxP1 * (dxP1 + dxP2) +
      4 * dx0 * (2 * dxP1 + dxP2)) * u0 +
    dx0 ^ 2 * (dx0 + 2 * dxP1 + dxP2) * uP1 -
    dx0 ^ 2 * (dx0 + dxP1) * uP2) / (4 * D)
  Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2

/-- Adaptive third-order nonuniform ENO3 reconstruction polynomial selecting among
$\{I_{j-2}, I_{j-1}, I_j\}$, $\{I_j, I_{j+1}, I_{j+2}\}$, and $\{I_{j-1}, I_j, I_{j+1}\}$ via
first- and second-order cell-midpoint divided differences. -/
noncomputable def eno3ReconPoly (dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2 : ℝ) :
    Polynomial ℝ :=
  let xM2 := -(dx0 / 2 + dxM1 + dxM2 / 2); let xM1 := -(dx0 / 2 + dxM1 / 2); let x0 : ℝ := 0
  let xP1 := dx0 / 2 + dxP1 / 2; let xP2 := dx0 / 2 + dxP1 + dxP2 / 2
  if |enoDivDiff1 x0 xM1 u0 uM1| ≤ |enoDivDiff1 x0 xP1 u0 uP1| ∧
      |enoDivDiff2 xM2 xM1 x0 uM2 uM1 u0| ≤ |enoDivDiff2 xM1 x0 xP1 uM1 u0 uP1| then
    eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0
  else if |enoDivDiff1 x0 xP1 u0 uP1| ≤ |enoDivDiff1 x0 xM1 u0 uM1| ∧
      |enoDivDiff2 x0 xP1 xP2 u0 uP1 uP2| ≤ |enoDivDiff2 xM1 x0 xP1 uM1 u0 uP1| then
    eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2
  else wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1

theorem eno3LeftPoly_def (dxM2 dxM1 dx0 uM2 uM1 u0 : ℝ) :
    eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0 =
      let D := (dxM2 + dxM1) * (dxM1 + dx0) * (dxM2 + dxM1 + dx0)
      let a := 3 * dx0 ^ 2 * ((dxM1 + dx0) * uM2 - (dxM2 + 2 * dxM1 + dx0) * uM1 +
        (dxM2 + dxM1) * u0) / D
      let b := dx0 * ((2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uM2 -
        (2 * dxM2 ^ 2 + 6 * dxM1 ^ 2 + 6 * dxM1 * dx0 + dx0 ^ 2 + 3 * dxM2 * (2 * dxM1 + dx0)) *
          uM1 + (dxM2 + dxM1) * (2 * dxM2 + 4 * dxM1 + 3 * dx0) * u0) / D
      let c := (-dx0 ^ 2 * (dxM1 + dx0) * uM2 + dx0 ^ 2 * (dxM2 + 2 * dxM1 + dx0) * uM1 +
        (4 * dxM2 ^ 2 * (dxM1 + dx0) + dxM1 * (4 * dxM1 ^ 2 + 8 * dxM1 * dx0 + 3 * dx0 ^ 2) +
          dxM2 * (8 * dxM1 ^ 2 + 12 * dxM1 * dx0 + 3 * dx0 ^ 2)) * u0) / (4 * D)
      Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2 := rfl

theorem eno3RightPoly_def (dx0 dxP1 dxP2 u0 uP1 uP2 : ℝ) :
    eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2 =
      let D := (dx0 + dxP1) * (dxP1 + dxP2) * (dx0 + dxP1 + dxP2)
      let a := 3 * dx0 ^ 2 * ((dxP1 + dxP2) * u0 - (dx0 + 2 * dxP1 + dxP2) * uP1 +
        (dx0 + dxP1) * uP2) / D
      let b := dx0 * (-(dxP1 + dxP2) * (3 * dx0 + 4 * dxP1 + 2 * dxP2) * u0 +
        (dx0 ^ 2 + 6 * dx0 * dxP1 + 6 * dxP1 ^ 2 + 3 * dx0 * dxP2 + 6 * dxP1 * dxP2 +
          2 * dxP2 ^ 2) * uP1 - (dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uP2) / D
      let c := ((dxP1 + dxP2) * (3 * dx0 ^ 2 + 4 * dxP1 * (dxP1 + dxP2) +
        4 * dx0 * (2 * dxP1 + dxP2)) * u0 + dx0 ^ 2 * (dx0 + 2 * dxP1 + dxP2) * uP1 -
        dx0 ^ 2 * (dx0 + dxP1) * uP2) / (4 * D)
      Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2 := rfl

theorem eno3ReconPoly_def (dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2 : ℝ) :
    eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2 =
      let xM2 := -(dx0 / 2 + dxM1 + dxM2 / 2); let xM1 := -(dx0 / 2 + dxM1 / 2); let x0 : ℝ := 0
      let xP1 := dx0 / 2 + dxP1 / 2; let xP2 := dx0 / 2 + dxP1 + dxP2 / 2
      if |enoDivDiff1 x0 xM1 u0 uM1| ≤ |enoDivDiff1 x0 xP1 u0 uP1| ∧
          |enoDivDiff2 xM2 xM1 x0 uM2 uM1 u0| ≤ |enoDivDiff2 xM1 x0 xP1 uM1 u0 uP1| then
        eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0
      else if |enoDivDiff1 x0 xP1 u0 uP1| ≤ |enoDivDiff1 x0 xM1 u0 uM1| ∧
          |enoDivDiff2 x0 xP1 xP2 u0 uP1 uP2| ≤ |enoDivDiff2 xM1 x0 xP1 uM1 u0 uP1| then
        eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2
      else wenoAO3CenterPoly dxM1 dx0 dxP1 uM1 u0 uP1 := rfl

private lemma stencilIntervals_left {dxM2 dxM1 dx0 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) :
    -1 / 2 - (dxM1 + dxM2) / dx0 < -1 / 2 - dxM1 / dx0 ∧
      -1 / 2 - dxM1 / dx0 < -1 / 2 ∧ (-1 / 2 : ℝ) < 1 / 2 := by
  have h1 : dxM1 / dx0 < (dxM1 + dxM2) / dx0 := div_lt_div_of_pos_right (by linarith) h0
  have h2 : 0 < dxM1 / dx0 := div_pos hM1 h0
  exact ⟨by linarith, by linarith, by norm_num⟩

private lemma stencilIntervals_right {dx0 dxP1 dxP2 : ℝ}
    (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2) :
    (-1 / 2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 2 + dxP1 / dx0 ∧
      1 / 2 + dxP1 / dx0 < 1 / 2 + (dxP1 + dxP2) / dx0 := by
  have h1 : 0 < dxP1 / dx0 := div_pos hP1 h0
  have h2 : dxP1 / dx0 < (dxP1 + dxP2) / dx0 := div_lt_div_of_pos_right (by linarith) h0
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- Equivalence of `eno3LeftPoly` and `eno3RightPoly` with the typo-repaired rational formulas
evaluated at the $s$-scaled cell integrals $\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$. -/
theorem eno3Stencils_eq_repairedScaled {dxM2 dxM1 dx0 dxP1 dxP2 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2)
    (uM2 uM1 u0 uP1 uP2 : ℝ) :
    let uHatM2 := (dxM2 / dx0) * uM2
    let uHatM1 := (dxM1 / dx0) * uM1
    let uHatP1 := (dxP1 / dx0) * uP1
    let uHatP2 := (dxP2 / dx0) * uP2
    let denL := dxM2 * dxM1 * (dxM2 + dxM1) * (dxM1 + dx0) * (dxM2 + dxM1 + dx0)
    let denR := dxP1 * (dx0 + dxP1) * dxP2 * (dxP1 + dxP2) * (dx0 + dxP1 + dxP2)
    eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0 =
      Polynomial.C ((-dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uHatM2 +
          dxM2 * dx0 ^ 3 * (dxM2 + 2 * dxM1 + dx0) * uHatM1 +
          dxM2 * dxM1 * (4 * dxM2 ^ 2 * (dxM1 + dx0) +
            dxM1 * (4 * dxM1 ^ 2 + 8 * dxM1 * dx0 + 3 * dx0 ^ 2) +
            dxM2 * (8 * dxM1 ^ 2 + 12 * dxM1 * dx0 + 3 * dx0 ^ 2)) * u0) / (4 * denL)) +
        Polynomial.C ((dxM1 * dx0 ^ 2 * (2 * dxM1 ^ 2 + 3 * dxM1 * dx0 + dx0 ^ 2) * uHatM2 -
          dxM2 * dx0 ^ 2 * (2 * dxM2 ^ 2 + 6 * dxM1 ^ 2 + 6 * dxM1 * dx0 + dx0 ^ 2 +
            3 * dxM2 * (2 * dxM1 + dx0)) * uHatM1 +
          dxM2 * dxM1 * (dxM2 + dxM1) * dx0 * (2 * dxM2 + 4 * dxM1 + 3 * dx0) * u0) / denL) *
          Polynomial.X +
        Polynomial.C ((3 * dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uHatM2 -
          3 * dxM2 * dx0 ^ 3 * (dxM2 + 2 * dxM1 + dx0) * uHatM1 +
          3 * dxM2 * dxM1 * (dxM2 + dxM1) * dx0 ^ 2 * u0) / denL) * Polynomial.X ^ 2 ∧
    eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2 =
      Polynomial.C ((dxP1 * dxP2 * (dxP1 + dxP2) * (3 * dx0 ^ 2 + 4 * dxP1 * (dxP1 + dxP2) +
            4 * dx0 * (2 * dxP1 + dxP2)) * u0 +
          dx0 ^ 3 * dxP2 * (dx0 + 2 * dxP1 + dxP2) * uHatP1 -
          dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uHatP2) / (4 * denR)) +
        Polynomial.C ((-1 * dx0 * dxP1 * dxP2 * (dxP1 + dxP2) * (3 * dx0 + 4 * dxP1 + 2 * dxP2) *
            u0 + dx0 ^ 2 * dxP2 * (dx0 ^ 2 + 6 * dx0 * dxP1 + 6 * dxP1 ^ 2 + 3 * dx0 * dxP2 +
            6 * dxP1 * dxP2 + 2 * dxP2 ^ 2) * uHatP1 -
          dx0 ^ 2 * dxP1 * (dx0 ^ 2 + 3 * dx0 * dxP1 + 2 * dxP1 ^ 2) * uHatP2) / denR) *
          Polynomial.X +
        Polynomial.C ((3 * dx0 ^ 2 * dxP1 * dxP2 * (dxP1 + dxP2) * u0 -
          3 * dx0 ^ 3 * dxP2 * (dx0 + 2 * dxP1 + dxP2) * uHatP1 +
          3 * dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uHatP2) / denR) * Polynomial.X ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [eno3LeftPoly_def]
    exact quadPoly_congr (by field_simp) (by field_simp) (by field_simp)
  · rw [eno3RightPoly_def]
    exact quadPoly_congr (by field_simp) (by field_simp) (by field_simp)

/-- Exact histopolation of `eno3LeftPoly` across $\{I_{j-2}, I_{j-1}, I_j\}$. -/
theorem eno3LeftPoly_cellAvgs {dxM2 dxM1 dx0 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (uM2 uM1 u0 : ℝ) :
    polyScaledAvg (-1 / 2 - (dxM1 + dxM2) / dx0) (-1 / 2 - dxM1 / dx0)
        (eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0) = uM2 ∧
      polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2)
        (eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0) = uM1 ∧
      polyScaledAvg (-1 / 2) (1 / 2)
        (eno3LeftPoly dxM2 dxM1 dx0 uM2 uM1 u0) = u0 := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_left hM2 hM1 h0
  rw [eno3LeftPoly_def]; dsimp only
  rw [polyScaledAvg_quadratic hs0, polyScaledAvg_quadratic hs1, polyScaledAvg_quadratic hs2]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Exact histopolation of `eno3RightPoly` across $\{I_j, I_{j+1}, I_{j+2}\}$. -/
theorem eno3RightPoly_cellAvgs {dx0 dxP1 dxP2 : ℝ}
    (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2) (u0 uP1 uP2 : ℝ) :
    polyScaledAvg (-1 / 2) (1 / 2)
        (eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2) = u0 ∧
      polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0)
        (eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2) = uP1 ∧
      polyScaledAvg (1 / 2 + dxP1 / dx0) (1 / 2 + (dxP1 + dxP2) / dx0)
        (eno3RightPoly dx0 dxP1 dxP2 u0 uP1 uP2) = uP2 := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_right h0 hP1 hP2
  rw [eno3RightPoly_def]; dsimp only
  rw [polyScaledAvg_quadratic hs0, polyScaledAvg_quadratic hs1, polyScaledAvg_quadratic hs2]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Exact quadratic polynomial reproduction of `eno3LeftPoly` from exact cell averages on any
positive nonuniform mesh. -/
theorem eno3LeftPoly_reproduces_deg_le_two {dxM2 dxM1 dx0 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ 2) :
    eno3LeftPoly dxM2 dxM1 dx0
        (polyScaledAvg (-1 / 2 - (dxM1 + dxM2) / dx0) (-1 / 2 - dxM1 / dx0) q)
        (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
        (polyScaledAvg (-1 / 2) (1 / 2) q) = q := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_left hM2 hM1 h0
  obtain ⟨hA1, hA2, hA3⟩ := eno3LeftPoly_cellAvgs hM2 hM1 h0
    (polyScaledAvg (-1 / 2 - (dxM1 + dxM2) / dx0) (-1 / 2 - dxM1 / dx0) q)
    (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
    (polyScaledAvg (-1 / 2) (1 / 2) q)
  exact eq_of_natDegree_le_two_of_polyScaledAvg_eq hs0 hs1 hs2
    (natDegree_quad_le_two _ _ _) hq hA1 hA2 hA3

/-- Exact quadratic polynomial reproduction of `eno3RightPoly` from exact cell averages on any
positive nonuniform mesh. -/
theorem eno3RightPoly_reproduces_deg_le_two {dx0 dxP1 dxP2 : ℝ}
    (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ 2) :
    eno3RightPoly dx0 dxP1 dxP2
        (polyScaledAvg (-1 / 2) (1 / 2) q)
        (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q)
        (polyScaledAvg (1 / 2 + dxP1 / dx0) (1 / 2 + (dxP1 + dxP2) / dx0) q) = q := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_right h0 hP1 hP2
  obtain ⟨hA1, hA2, hA3⟩ := eno3RightPoly_cellAvgs h0 hP1 hP2
    (polyScaledAvg (-1 / 2) (1 / 2) q)
    (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q)
    (polyScaledAvg (1 / 2 + dxP1 / dx0) (1 / 2 + (dxP1 + dxP2) / dx0) q)
  exact eq_of_natDegree_le_two_of_polyScaledAvg_eq hs0 hs1 hs2
    (natDegree_quad_le_two _ _ _) hq hA1 hA2 hA3

/-- Unconditional center cell-average conservation of `eno3ReconPoly`: every adaptive branch
preserves the exact center cell average `u0` on $I_j$. -/
theorem eno3ReconPoly_cellAvg_center {dxM2 dxM1 dx0 dxP1 dxP2 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2)
    (uM2 uM1 u0 uP1 uP2 : ℝ) :
    polyScaledAvg (-1 / 2) (1 / 2)
        (eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2 uM2 uM1 u0 uP1 uP2) = u0 := by
  rw [eno3ReconPoly_def]; dsimp only; split_ifs
  · exact (eno3LeftPoly_cellAvgs hM2 hM1 h0 uM2 uM1 u0).2.2
  · exact (eno3RightPoly_cellAvgs h0 hP1 hP2 u0 uP1 uP2).1
  · exact (wenoAO3CenterPoly_cellAvgs hM1 h0 hP1 uM1 u0 uP1).2.1

/-- Third-order polynomial exactness of adaptive `eno3ReconPoly`: on any positive nonuniform mesh,
`eno3ReconPoly` reproduces every polynomial `q : Polynomial ℝ` of degree `≤ 2` identically from its
exact cell averages across $\{I_{j-2}, I_{j-1}, I_j, I_{j+1}, I_{j+2}\}$. -/
theorem eno3ReconPoly_reproduces_deg_le_two {dxM2 dxM1 dx0 dxP1 dxP2 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ 2) :
    eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2
        (polyScaledAvg (-1 / 2 - (dxM1 + dxM2) / dx0) (-1 / 2 - dxM1 / dx0) q)
        (polyScaledAvg (-1 / 2 - dxM1 / dx0) (-1 / 2) q)
        (polyScaledAvg (-1 / 2) (1 / 2) q)
        (polyScaledAvg (1 / 2) (1 / 2 + dxP1 / dx0) q)
        (polyScaledAvg (1 / 2 + dxP1 / dx0) (1 / 2 + (dxP1 + dxP2) / dx0) q) = q := by
  rw [eno3ReconPoly_def]; dsimp only; split_ifs
  · exact eno3LeftPoly_reproduces_deg_le_two hM2 hM1 h0 hq
  · exact eno3RightPoly_reproduces_deg_le_two h0 hP1 hP2 hq
  · exact wenoAO3CenterPoly_reproduces_deg_le_two hM1 h0 hP1 hq

/-- Shock-avoidance witness (shock to the right of $I_j$): on piecewise-constant shock data
`(4, 4, 4, 0, 0)` on any positive nonuniform mesh, `eno3ReconPoly` selects the smooth left stencil
`{I_{j-2}, I_{j-1}, I_j}` and reconstructs the oscillation-free constant `Polynomial.C 4`. -/
theorem eno3ReconPoly_shock_left {dxM2 dxM1 dx0 : ℝ}
    (hM2 : 0 < dxM2) (hM1 : 0 < dxM1) (h0 : 0 < dx0) (dxP1 dxP2 : ℝ) :
    eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2 4 4 4 0 0 = Polynomial.C 4 := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_left hM2 hM1 h0
  rw [eno3ReconPoly_def]; dsimp only
  split_ifs with hL
  · have h := eno3LeftPoly_reproduces_deg_le_two hM2 hM1 h0
      (Polynomial.natDegree_C (4 : ℝ) ▸ Nat.zero_le 2)
    rwa [polyScaledAvg_C hs0, polyScaledAvg_C hs1, polyScaledAvg_C hs2] at h
  · exfalso; apply hL
    simp only [enoDivDiff1_const, enoDivDiff2_const, abs_zero, abs_nonneg, and_self]
  · exfalso; apply hL
    simp only [enoDivDiff1_const, enoDivDiff2_const, abs_zero, abs_nonneg, and_self]

/-- Shock-avoidance witness (shock to the left of $I_j$): on piecewise-constant shock data
`(0, 0, 4, 4, 4)` on any positive nonuniform mesh, `eno3ReconPoly` rejects the left branch, selects
`{I_j, I_{j+1}, I_{j+2}}`, and reconstructs the oscillation-free constant `Polynomial.C 4`. -/
theorem eno3ReconPoly_shock_right (dxM2 : ℝ) {dxM1 dx0 dxP1 dxP2 : ℝ}
    (hM1 : 0 < dxM1) (h0 : 0 < dx0) (hP1 : 0 < dxP1) (hP2 : 0 < dxP2) :
    eno3ReconPoly dxM2 dxM1 dx0 dxP1 dxP2 0 0 4 4 4 = Polynomial.C 4 := by
  obtain ⟨hs0, hs1, hs2⟩ := stencilIntervals_right h0 hP1 hP2
  have hdd_pos : 0 < |enoDivDiff1 0 (-(dx0 / 2 + dxM1 / 2)) 4 0| := by
    rw [enoDivDiff1_def]
    exact abs_pos.mpr (div_ne_zero (by norm_num) (ne_of_gt (by linarith)))
  rw [eno3ReconPoly_def]; dsimp only
  split_ifs with hL hR
  · exfalso
    have h1 := hL.1
    rw [enoDivDiff1_const, abs_zero] at h1
    linarith
  · have h := eno3RightPoly_reproduces_deg_le_two h0 hP1 hP2
      (Polynomial.natDegree_C (4 : ℝ) ▸ Nat.zero_le 2)
    rwa [polyScaledAvg_C hs0, polyScaledAvg_C hs1, polyScaledAvg_C hs2] at h
  · exfalso; apply hR
    simp only [enoDivDiff1_const, enoDivDiff2_const, abs_zero, abs_nonneg, and_self]

end ENO3Recon

/-! ### Formal Source-Errata Witnesses for Literal Printed Formulas -/

section SourceErrataWitnesses

/-- Literal printed expression for $a_c$ in WENO-AO3 with $\Delta x_{j+1}^3$ on the third term. -/
noncomputable def paperLiteralWenoAc (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) : ℝ :=
  (3 * dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uM1 -
    3 * dxM1 * dx0 ^ 2 * dxP1 * (dxM1 + 2 * dx0 + dxP1) * u0 +
    3 * dxM1 * dxP1 ^ 3 * (dxM1 + dx0) * uP1) /
    (dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1))

/-- Literal printed expression for $a_l$ in WENO-AO3. -/
noncomputable def paperLiteralWenoAl (dxM1 dx0 uM1 u0 : ℝ) : ℝ :=
  2 * (-dx0 * uM1 * dx0 + dxM1 * u0 * dx0) / (dxM1 * (dxM1 + dx0))

/-- Literal printed expression for $a_r$ in WENO-AO3 using shifted arguments `(uM1, u0)`. -/
noncomputable def paperLiteralWenoAr (dx0 dxP1 uM1 u0 : ℝ) : ℝ :=
  2 * (-dxP1 * uM1 * dx0 + dx0 * u0 * dx0) / (dxP1 * (dxP1 + dx0))

/-- Literal printed expression for $\beta_c$ in WENO-AO3 with $\Delta x_{j+1}^2$ in two places. -/
noncomputable def paperLiteralWenoBetaC (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) : ℝ :=
  (39 * dx0 ^ 4 *
      (-dxM1 * dxP1 * (dxM1 + dxP1) * u0 + dx0 ^ 2 * (dxP1 * uM1 + dxM1 * uP1) +
        dx0 * (dxP1 ^ 2 * uM1 - 2 * dxM1 * dxP1 * u0 + dxM1 ^ 2 * uP1)) ^ 2 +
    dxP1 ^ 2 *
      (2 * dxM1 * dxP1 * (dxM1 ^ 2 - dxP1 ^ 2) * u0 + dx0 ^ 3 * (dxP1 * uM1 - dxM1 * uP1) +
        3 * dxP1 ^ 2 * (dxP1 ^ 2 * uM1 - dxM1 ^ 2 * uP1) +
        dx0 * (2 * dxP1 ^ 3 * uM1 + 3 * dxM1 ^ 2 * dxP1 * u0 -
          3 * dxM1 * dxP1 ^ 2 * u0 - 2 * dxM1 ^ 3 * uP1)) ^ 2) /
    (dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)) ^ 2

/-- Sum $w_c + w_l + w_r$ of the literal unnormalized WENO-AO3 weights. -/
noncomputable def paperLiteralWenoUnnormSum (ε τ βc βl βr : ℝ) : ℝ :=
  wenoAO3RawWeight ε τ (wenoAO3LinearWeights 0) βc +
    wenoAO3RawWeight ε τ (wenoAO3LinearWeights 1) βl +
    wenoAO3RawWeight ε τ (wenoAO3LinearWeights 2) βr

/-- Literal printed expression for $a$ in the ENO3 left stencil $\{I_{j-2}, I_{j-1}, I_j\}$ with
$(\Delta x_{j-2} + 2\Delta x_{j-1} + \Delta x_{j-1})$ on the middle term. -/
noncomputable def paperLiteralEnoLeftA (dxM2 dxM1 dx0 uM2 uM1 u0 : ℝ) : ℝ :=
  (3 * dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uM2 -
    3 * dxM2 * dx0 ^ 3 * (dxM2 + 2 * dxM1 + dxM1) * uM1 +
    3 * dxM2 * dxM1 * (dxM2 + dxM1) * dx0 ^ 2 * u0) /
    (dxM2 * dxM1 * (dxM2 + dxM1) * (dxM1 + dx0) * (dxM2 + dxM1 + dx0))

theorem paperLiteralWenoAc_def (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    paperLiteralWenoAc dxM1 dx0 dxP1 uM1 u0 uP1 =
      (3 * dx0 ^ 3 * dxP1 * (dx0 + dxP1) * uM1 -
        3 * dxM1 * dx0 ^ 2 * dxP1 * (dxM1 + 2 * dx0 + dxP1) * u0 +
        3 * dxM1 * dxP1 ^ 3 * (dxM1 + dx0) * uP1) /
        (dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)) := rfl

theorem paperLiteralWenoAl_def (dxM1 dx0 uM1 u0 : ℝ) :
    paperLiteralWenoAl dxM1 dx0 uM1 u0 =
      2 * (-dx0 * uM1 * dx0 + dxM1 * u0 * dx0) / (dxM1 * (dxM1 + dx0)) := rfl

theorem paperLiteralWenoAr_def (dx0 dxP1 uM1 u0 : ℝ) :
    paperLiteralWenoAr dx0 dxP1 uM1 u0 =
      2 * (-dxP1 * uM1 * dx0 + dx0 * u0 * dx0) / (dxP1 * (dxP1 + dx0)) := rfl

theorem paperLiteralWenoBetaC_def (dxM1 dx0 dxP1 uM1 u0 uP1 : ℝ) :
    paperLiteralWenoBetaC dxM1 dx0 dxP1 uM1 u0 uP1 =
      (39 * dx0 ^ 4 * (-dxM1 * dxP1 * (dxM1 + dxP1) * u0 + dx0 ^ 2 * (dxP1 * uM1 + dxM1 * uP1) +
        dx0 * (dxP1 ^ 2 * uM1 - 2 * dxM1 * dxP1 * u0 + dxM1 ^ 2 * uP1)) ^ 2 + dxP1 ^ 2 *
        (2 * dxM1 * dxP1 * (dxM1 ^ 2 - dxP1 ^ 2) * u0 + dx0 ^ 3 * (dxP1 * uM1 - dxM1 * uP1) +
        3 * dxP1 ^ 2 * (dxP1 ^ 2 * uM1 - dxM1 ^ 2 * uP1) + dx0 * (2 * dxP1 ^ 3 * uM1 +
        3 * dxM1 ^ 2 * dxP1 * u0 - 3 * dxM1 * dxP1 ^ 2 * u0 - 2 * dxM1 ^ 3 * uP1)) ^ 2) /
        (dxM1 * (dxM1 + dx0) * dxP1 * (dx0 + dxP1) * (dxM1 + dx0 + dxP1)) ^ 2 := rfl

theorem paperLiteralWenoUnnormSum_def (ε τ βc βl βr : ℝ) :
    paperLiteralWenoUnnormSum ε τ βc βl βr = wenoAO3RawWeight ε τ (wenoAO3LinearWeights 0) βc +
      wenoAO3RawWeight ε τ (wenoAO3LinearWeights 1) βl +
      wenoAO3RawWeight ε τ (wenoAO3LinearWeights 2) βr := rfl

theorem paperLiteralEnoLeftA_def (dxM2 dxM1 dx0 uM2 uM1 u0 : ℝ) :
    paperLiteralEnoLeftA dxM2 dxM1 dx0 uM2 uM1 u0 = (3 * dxM1 * dx0 ^ 3 * (dxM1 + dx0) * uM2 -
      3 * dxM2 * dx0 ^ 3 * (dxM2 + 2 * dxM1 + dxM1) * uM1 +
      3 * dxM2 * dxM1 * (dxM2 + dxM1) * dx0 ^ 2 * u0) /
      (dxM2 * dxM1 * (dxM2 + dxM1) * (dxM1 + dx0) * (dxM2 + dxM1 + dx0)) := rfl

/-- Counterexample to `paperLiteralWenoAc` on positive nonuniform widths `(3, 5, 7)`: both on
constant cell averages `(1, 1, 1)` and on constant $s$-scaled integrals `(3/5, 1, 7/5)`, the
literal quadratic coefficient fails to vanish. -/
theorem paperLiteralWenoAc_const_ne_zero :
    paperLiteralWenoAc 3 5 7 1 1 1 = 49 / 60 ∧ paperLiteralWenoAc 3 5 7 1 1 1 ≠ 0 ∧
      paperLiteralWenoAc 3 5 7 (3 / 5) 1 (7 / 5) = 109 / 150 ∧
      paperLiteralWenoAc 3 5 7 (3 / 5) 1 (7 / 5) ≠ 0 := by norm_num [paperLiteralWenoAc_def]

/-- Counterexample to `paperLiteralWenoAl` on positive nonuniform widths `(3, 5)` and constant
cell averages `(1, 1)`: the literal slope equals `-5/6 ≠ 0`. -/
theorem paperLiteralWenoAl_const_ne_zero :
    paperLiteralWenoAl 3 5 1 1 = -5 / 6 ∧ paperLiteralWenoAl 3 5 1 1 ≠ 0 := by
  norm_num [paperLiteralWenoAl_def]

/-- Counterexample to `paperLiteralWenoAr` on positive nonuniform widths `(3, 5, 7)` (for constant
cell averages, constant $s$-scaled integrals, and nonuniform linear data $u(s) = s$) and on uniform
widths `(1, 1, 1)` with right-constant data `(1, 0, 0)`. -/
theorem paperLiteralWenoAr_counterexamples :
    paperLiteralWenoAr 5 7 1 1 = -5 / 21 ∧
      paperLiteralWenoAr 5 7 (3 / 5) 1 = 2 / 21 ∧
      paperLiteralWenoAr 5 7 (-12 / 25) 0 ≠ (wenoAO3RightPoly 5 7 0 (6 / 5)).coeff 1 ∧
      paperLiteralWenoAr 1 1 1 0 ≠ (wenoAO3RightPoly 1 1 0 0).coeff 1 := by
  simp only [paperLiteralWenoAr_def, wenoAO3RightPoly_def, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_one]
  norm_num

/-- Counterexample to `paperLiteralWenoBetaC` on positive nonuniform widths `(3, 5, 7)`: both on
constant cell averages `(1, 1, 1)` and on constant $s$-scaled integrals `(3/5, 1, 7/5)`, the
literal smoothness indicator is strictly positive instead of zero. -/
theorem paperLiteralWenoBetaC_const_pos :
    paperLiteralWenoBetaC 3 5 7 1 1 1 = 21575 / 7938 ∧
      0 < paperLiteralWenoBetaC 3 5 7 1 1 1 ∧
      paperLiteralWenoBetaC 3 5 7 (3 / 5) 1 (7 / 5) = 49 / 625 ∧
      0 < paperLiteralWenoBetaC 3 5 7 (3 / 5) 1 (7 / 5) := by
  norm_num [paperLiteralWenoBetaC_def]

/-- Counterexample to unnormalized WENO-AO3 weights: whenever `0 < ε`, smoothness indicators are
nonnegative, and `τ ≠ 0`, the unnormalized weight sum strictly exceeds `1` (violating partition of
unity). -/
theorem paperLiteralWenoUnnormSum_gt_one {ε τ βc βl βr : ℝ}
    (hε : 0 < ε) (hτ : τ ≠ 0) (hβc : 0 ≤ βc) (hβl : 0 ≤ βl) (hβr : 0 ≤ βr) :
    1 < paperLiteralWenoUnnormSum ε τ βc βl βr ∧
      paperLiteralWenoUnnormSum ε τ βc βl βr ≠ 1 := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  have hc : 0 < τ ^ 2 / (βc + ε) ^ 2 := div_pos hτ2 (sq_pos_of_pos (by linarith))
  have hl : 0 < τ ^ 2 / (βl + ε) ^ 2 := div_pos hτ2 (sq_pos_of_pos (by linarith))
  have hr : 0 < τ ^ 2 / (βr + ε) ^ 2 := div_pos hτ2 (sq_pos_of_pos (by linarith))
  have h0 : wenoAO3LinearWeights 0 = 9 / 10 := rfl
  have h1 : wenoAO3LinearWeights 1 = 1 / 20 := rfl
  have h2 : wenoAO3LinearWeights 2 = 1 / 20 := rfl
  rw [paperLiteralWenoUnnormSum_def, h0, h1, h2, wenoAO3RawWeight_def, wenoAO3RawWeight_def,
    wenoAO3RawWeight_def]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to `paperLiteralEnoLeftA` on positive nonuniform widths `(2, 3, 5)`: both on
constant cell averages `(1, 1, 1)` and on constant $s$-scaled integrals `(2/5, 3/5, 1)`, the
literal quadratic coefficient fails to vanish. -/
theorem paperLiteralEnoLeftA_const_ne_zero :
    paperLiteralEnoLeftA 2 3 5 1 1 1 = 5 / 4 ∧
      paperLiteralEnoLeftA 2 3 5 1 1 1 ≠ 0 ∧
      paperLiteralEnoLeftA 2 3 5 (2 / 5) (3 / 5) 1 = 3 / 8 ∧
      paperLiteralEnoLeftA 2 3 5 (2 / 5) (3 / 5) 1 ≠ 0 := by
  norm_num [paperLiteralEnoLeftA_def]

end SourceErrataWitnesses

end Papers.arxiv_2405_09835
