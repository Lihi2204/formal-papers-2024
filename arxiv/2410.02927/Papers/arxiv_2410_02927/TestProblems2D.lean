module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.AlgorithmConvergence
import Papers.arxiv_2410_02927.BoundaryTreatment

/-!
# 2D Numerical Test Boundary Treatments and Appendix C (`\label{sec:exp2d}`, `\label{app:C}`)

Formalizes the boundary treatment specializations, finite-difference corner bridges, and
two-dimensional test problem from Section 5.3 (`\label{sec:exp2d}`, lines 720–771) and Appendix C
(`\label{app:C}`, lines 1134–1293) of González-Tabernero, López-Salas, Castro-Díaz, and
García-Rodríguez (`arXiv:2410.02927`):

1. **Appendix C.1–C.3 algebraic solves and Taylorized updates**: exact stage spatial derivatives
   `linearHeat2DStage1Ux` and `linearHeat2DStage1Uy`, Option 1 algebraic rational solves and
   Option 2 Taylorized formulas (`linearHeat2DStage{1,2,3}Opt{1,2}`), exact algebraic equivalences
   (`linearHeat2DStage{1,2,3}Opt1_iff`), and exact stage comparison `linearHeat2D_alg3_eq` with
   `alg3StageU` at $k = 2$ and `calvo3Tableau`.
2. **Section 5.3 & Appendix C.4 boundary finite-difference bridges**: $\mathcal{O}(\tau^3)$ stage
   convergence on `convHeat2DSol A C` for south-west
   (`alg3_u_convHeat2DSol_swCorner_isBigO`) and south-east (`alg3_u_convHeat2DSol_seCorner_isBigO`)
   boundary corners alongside the interior south boundary, combined with the $\mathcal{O}(\tau^4)$
   IMEX boundary readout theorem (`convHeat2DSol_section53_readout_isBigO`), denominator positivity
   (`convHeat2DSol_benchmark_den_pos`) for Table 3 parameters ($C = 0.1$, $D = 1$), and the
   genuine-carrier disproof `convHeat2DSol_swCornerUnrepaired_erratum` for the south-west corner
   stencil formula of line 1282.

## Main declarations

- `linearHeat2DStage1Ux`, `linearHeat2DStage1Uy`, `linearHeat2DStage1Opt1`,
  `linearHeat2DStage1Opt2`, `linearHeat2DStage2Opt1`, `linearHeat2DStage2Opt2`,
  `linearHeat2DStage3Opt1`, `linearHeat2DStage3Opt2`, `linearHeat2DStage1Opt1_iff`,
  `linearHeat2DStage2Opt1_iff`, `linearHeat2DStage3Opt1_iff`, `linearHeat2D_alg3_eq`.
- `convHeat2DUyx`, `convHeat2DPsiX`, `convHeat2DPsiY`, `linearHeat2DXiOp`,
  `alg3_u_convHeat2DSol_swCorner_isBigO`, `alg3_u_convHeat2DSol_seCorner_isBigO`,
  `convHeat2DSol_section53_readout_isBigO`, `convHeat2DSol_benchmark_den_pos`,
  `convHeat2DSol_swCornerUnrepaired_erratum`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 5.3 (`\label{sec:exp2d}`, Table `\label{tb-linear2d-sourceterms}`, lines 720–771).
  - Appendix C (`\label{app:C}`, subsections `\label{sm:2d_1st}`–`\label{sm:2d_4th}`, lines
    1134–1293).

## Formalization notes

- Appendix C.4 (`\label{sm:2d_4th}`, line 1282 of `arXiv:2410.02927`): in the south-west corner
  approximation of $\hat{u}_{xxy}(x, y)$, the middle row omits the factor `4` on
  $(\hat{u}_x)_{i+1,j+1}$. On `convHeat2DSol 1 C` at the corner `(-1, -1, 0)` with uniform step
  $\Delta x = \Delta y = \lambda \tau$ ($\lambda \ne 0$), `convHeat2DSol_swCornerUnrepaired_erratum`
  shows that the literal stencil diverges at rate $-3\cos^2(1) / (\lambda \tau)^2$ as $\tau \to 0$.
-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927


/-! ### Private Asymptotic Helpers -/

private lemma tendsto_add_mul_nhds2D (t₀ c : ℝ) :
    Tendsto (fun τ : ℝ ↦ t₀ + c * τ) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds (x := t₀)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)

private lemma continuous_comp_isBigO_one2D {f : ℝ → ℝ} (hf : Continuous f) (t₀ c : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) : (fun τ ↦ f (t₀ + c * τ)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  (((hf.tendsto t₀).comp (tendsto_add_mul_nhds2D t₀ c)).mono_left hl).isBigO_one ℝ

private lemma den_ne_zero_of_ball2D {x : ℝ} (h : x ∈ Metric.ball (1 : ℝ) (1 / 2)) : x ≠ 0 := by
  simp only [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at h
  linarith

private lemma isBigO_div_one2D {num den g : ℝ → ℝ} {l : Filter ℝ}
    (hden : Tendsto den l (𝓝 1)) (hnum : num =O[l] g) : (fun τ ↦ num τ / den τ) =O[l] g := by
  have hinv : (fun τ ↦ (den τ)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [hden (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
    have hmem := abs_sub_lt_iff.mp (Metric.mem_ball.mp hτ)
    have hgt : (1 / 2 : ℝ) < den τ := by linarith [hmem.1, hmem.2]
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (by linarith),
      inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  exact (hnum.mul hinv).congr (fun _ ↦ (div_eq_mul_inv _ _).symm) (fun _ ↦ mul_one _)

private lemma contDiff_one_sub_isBigO2D {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t₀ c : ℝ) :
    (fun τ : ℝ ↦ f (t₀ + c * τ) - f t₀) =O[𝓝 0] (fun τ ↦ τ) := by
  have hc : ContDiff ℝ 1 (fun τ ↦ f (t₀ + c * τ)) :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  simpa [algTaylor_one, iteratedDeriv_zero] using
    (algTaylor_iteratedDeriv_sub_isBigO (m := 1) le_rfl hc 0 1).neg_left.congr
      (fun _ ↦ by simp) (fun _ ↦ by simp)

/-! ### 1. Appendix C.1–C.3: Stage Formulas and Algorithm 3 Comparison -/

section AppendixC

/-- Appendix C.1 Stage 1 explicit horizontal derivative $u_x^{n,1}$ (`\eqref{eq:uxn1}`). -/
noncomputable def linearHeat2DStage1Ux
    (γ C D τ ux0 uxx0 uyx0 uxxx0 uyyx0 : ℝ) : ℝ :=
  ux0 + γ * τ * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0)

lemma linearHeat2DStage1Ux_def (γ C D τ ux0 uxx0 uyx0 uxxx0 uyyx0 : ℝ) :
    linearHeat2DStage1Ux γ C D τ ux0 uxx0 uyx0 uxxx0 uyyx0 =
      ux0 + γ * τ * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) := rfl

@[simp, grind =] lemma linearHeat2DStage1Ux_apply (γ C D τ ux0 uxx0 uyx0 uxxx0 uyyx0 : ℝ) :
    linearHeat2DStage1Ux γ C D τ ux0 uxx0 uyx0 uxxx0 uyyx0 =
      ux0 + γ * τ * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) := rfl

/-- Appendix C.1 Stage 1 explicit vertical derivative $u_y^{n,1}$ (`\eqref{eq:uyn1}`). -/
noncomputable def linearHeat2DStage1Uy
    (γ C D τ uy0 uxy0 uyy0 uxxy0 uyyy0 : ℝ) : ℝ :=
  uy0 + γ * τ * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)

lemma linearHeat2DStage1Uy_def (γ C D τ uy0 uxy0 uyy0 uxxy0 uyyy0 : ℝ) :
    linearHeat2DStage1Uy γ C D τ uy0 uxy0 uyy0 uxxy0 uyyy0 =
      uy0 + γ * τ * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0) := rfl

@[simp, grind =] lemma linearHeat2DStage1Uy_apply (γ C D τ uy0 uxy0 uyy0 uxxy0 uyyy0 : ℝ) :
    linearHeat2DStage1Uy γ C D τ uy0 uxy0 uyy0 uxxy0 uyyy0 =
      uy0 + γ * τ * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0) := rfl

/-- Appendix C.1 Stage 1 Option 1 (algebraic rational solve, lines 1184–1188). -/
noncomputable def linearHeat2DStage1Opt1
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 : ℝ) : ℝ :=
  un + (1 / (1 + γ * τ * (2 * D - 1))) * (γ * τ * ut1 -
    γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
    γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0))

lemma linearHeat2DStage1Opt1_def
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 : ℝ) :
    linearHeat2DStage1Opt1 γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 =
      un + (1 / (1 + γ * τ * (2 * D - 1))) * (γ * τ * ut1 -
        γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
        γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)) :=
  rfl

@[simp, grind =] lemma linearHeat2DStage1Opt1_apply
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 : ℝ) :
    linearHeat2DStage1Opt1 γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 =
      un + (1 / (1 + γ * τ * (2 * D - 1))) * (γ * τ * ut1 -
        γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
        γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)) :=
  rfl

/-- Appendix C.1 Stage 1 Option 2 (Taylorized update, lines 1192–1195). -/
noncomputable def linearHeat2DStage1Opt2
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 : ℝ) : ℝ :=
  un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (2 * D - 1) * ut0 -
    γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
    γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)

lemma linearHeat2DStage1Opt2_def
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 : ℝ) :
    linearHeat2DStage1Opt2
        γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 =
      un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (2 * D - 1) * ut0 -
        γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
        γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0) :=
  rfl

@[simp, grind =] lemma linearHeat2DStage1Opt2_apply
    (γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 : ℝ) :
    linearHeat2DStage1Opt2
        γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 =
      un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (2 * D - 1) * ut0 -
        γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
        γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0) :=
  rfl

/-- Appendix C.2 Stage 2 Option 1 (algebraic rational solve, lines 1217–1219). -/
noncomputable def linearHeat2DStage2Opt1
    (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 : ℝ) : ℝ :=
  un + (τ / (1 + γ * τ * (2 * D - 1))) * (α1 * ut1 + γ * ut2 +
    ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) -
    C * ((1 + γ) / 2) * (ux1 - ux0) - C * ((1 + γ) / 2) * (uy1 - uy0))

lemma linearHeat2DStage2Opt1_def (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 : ℝ) :
    linearHeat2DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 =
      un + (τ / (1 + γ * τ * (2 * D - 1))) * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) -
        C * ((1 + γ) / 2) * (ux1 - ux0) - C * ((1 + γ) / 2) * (uy1 - uy0)) := rfl

@[simp, grind =] lemma linearHeat2DStage2Opt1_apply
    (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 : ℝ) :
    linearHeat2DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 =
      un + (τ / (1 + γ * τ * (2 * D - 1))) * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) -
        C * ((1 + γ) / 2) * (ux1 - ux0) - C * ((1 + γ) / 2) * (uy1 - uy0)) := rfl

/-- Appendix C.2 Stage 2 Option 2 (Taylorized update, lines 1224–1225). -/
noncomputable def linearHeat2DStage2Opt2
    (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut0 ut1 ut2 : ℝ) : ℝ :=
  un + α1 * τ * ut1 + γ * τ * ut2 - γ * τ ^ 2 * (2 * D - 1) * ((1 + γ) / 2 * ut0) +
    ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
    C * τ * ((1 + γ) / 2) * (ux1 - ux0) - C * τ * ((1 + γ) / 2) * (uy1 - uy0)

lemma linearHeat2DStage2Opt2_def (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut0 ut1 ut2 : ℝ) :
    linearHeat2DStage2Opt2 γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut0 ut1 ut2 =
      un + α1 * τ * ut1 + γ * τ * ut2 - γ * τ ^ 2 * (2 * D - 1) * ((1 + γ) / 2 * ut0) +
        ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
        C * τ * ((1 + γ) / 2) * (ux1 - ux0) - C * τ * ((1 + γ) / 2) * (uy1 - uy0) := rfl

@[simp, grind =] lemma linearHeat2DStage2Opt2_apply
    (γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut0 ut1 ut2 : ℝ) :
    linearHeat2DStage2Opt2 γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut0 ut1 ut2 =
      un + α1 * τ * ut1 + γ * τ * ut2 - γ * τ ^ 2 * (2 * D - 1) * ((1 + γ) / 2 * ut0) +
        ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
        C * τ * ((1 + γ) / 2) * (ux1 - ux0) - C * τ * ((1 + γ) / 2) * (uy1 - uy0) := rfl

/-- Appendix C.3 Stage 3 Option 1 (algebraic rational solve, lines 1247–1249). -/
noncomputable def linearHeat2DStage3Opt1
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 : ℝ) : ℝ :=
  un + (τ / (1 + γ * τ * (2 * D - 1))) *
    ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
      (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
      (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0) - C * (uy1 - uy0))

lemma linearHeat2DStage3Opt1_def
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 : ℝ) :
    linearHeat2DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 =
      un + (τ / (1 + γ * τ * (2 * D - 1))) *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0) - C * (uy1 - uy0)) := rfl

@[simp, grind =] lemma linearHeat2DStage3Opt1_apply
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 : ℝ) :
    linearHeat2DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 =
      un + (τ / (1 + γ * τ * (2 * D - 1))) *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0) - C * (uy1 - uy0)) := rfl

/-- Appendix C.3 Stage 3 Option 2 (Taylorized update, lines 1254–1256). -/
noncomputable def linearHeat2DStage3Opt2
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 : ℝ) : ℝ :=
  un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 -
    γ * τ ^ 2 * (2 * D - 1) * ut0 +
    (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
    (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - C * τ * (uy1 - uy0)

lemma linearHeat2DStage3Opt2_def
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 : ℝ) :
    linearHeat2DStage3Opt2 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 =
      un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 -
        γ * τ ^ 2 * (2 * D - 1) * ut0 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - C * τ * (uy1 - uy0) := rfl

@[simp, grind =] lemma linearHeat2DStage3Opt2_apply
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 : ℝ) :
    linearHeat2DStage3Opt2 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 =
      un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 -
        γ * τ ^ 2 * (2 * D - 1) * ut0 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - C * τ * (uy1 - uy0) := rfl

/-- Exact algebraic equivalence between the Stage 1 2D linear PDE elimination equation and Option 1
(`linearHeat2DStage1Opt1`) whenever `1 + γ * τ * (2 * D - 1) ≠ 0`. -/
theorem linearHeat2DStage1Opt1_iff
    {γ C D τ un u1 ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 : ℝ}
    (hden : 1 + γ * τ * (2 * D - 1) ≠ 0) :
    u1 - un = γ * τ * (ut1 - (2 * D - 1) * (u1 - un)) -
        γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
        γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0) ↔
      u1 = linearHeat2DStage1Opt1
        γ C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut1 := by
  rw [linearHeat2DStage1Opt1_apply]
  constructor
  · intro h
    set R := γ * τ * ut1 -
      γ ^ 2 * τ ^ 2 * C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) -
      γ ^ 2 * τ ^ 2 * C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)
    have hmul : (1 + γ * τ * (2 * D - 1)) * (u1 - un) = R := by
      dsimp only [R]; linarith
    have hdiv : u1 - un = (1 / (1 + γ * τ * (2 * D - 1))) * R := by
      rw [one_div, inv_mul_eq_div, eq_div_iff hden]; linarith
    linarith
  · intro h; rw [h]; field_simp [hden]; ring

private lemma linear_stage_solve_iff {γ D τ un u rhs : ℝ} (hτ : τ ≠ 0)
    (hden : 1 + γ * τ * (2 * D - 1) ≠ 0) :
    (u - un) / τ = rhs + γ * (-(2 * D - 1)) * (u - un) ↔
      u = un + (τ / (1 + γ * τ * (2 * D - 1))) * rhs := by
  constructor
  · intro h
    have heq : u - un = τ * (rhs + γ * (-(2 * D - 1)) * (u - un)) := by
      simpa [mul_div_cancel₀ _ hτ] using congrArg (τ * ·) h
    have hbal : (1 + γ * τ * (2 * D - 1)) * (u - un) = τ * rhs := by linarith
    have hdiv : u - un = (τ / (1 + γ * τ * (2 * D - 1))) * rhs := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith
    linarith
  · intro h
    have h1 : u - un = τ * rhs / (1 + γ * τ * (2 * D - 1)) := by rw [h]; ring
    have h2 : (1 + γ * τ * (2 * D - 1)) * (u - un) = τ * rhs := by rw [h1, mul_div_cancel₀ _ hden]
    have h3 : (u - un) / τ = rhs - γ * (2 * D - 1) * (u - un) := by
      rw [div_eq_iff hτ]; linear_combination h2
    linarith

/-- Exact algebraic equivalence between the Stage 2 2D linear PDE elimination equation and Option 1
(`linearHeat2DStage2Opt1`) whenever `τ ≠ 0` and `1 + γ * τ * (2 * D - 1) ≠ 0`. -/
theorem linearHeat2DStage2Opt1_iff {γ α1 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + γ * τ * (2 * D - 1) ≠ 0) :
    (u2 - un) / τ = α1 * ut1 + γ * ut2 + γ * (-(2 * D - 1)) * (u2 - un) +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) -
        C * ((1 + γ) / 2) * (ux1 - ux0) - C * ((1 + γ) / 2) * (uy1 - uy0) ↔
      u2 = linearHeat2DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 uy0 uy1 ut1 ut2 := by
  rw [linearHeat2DStage2Opt1_apply, ← linear_stage_solve_iff hτ hden]
  ring_nf

/-- Exact algebraic equivalence between the Stage 3 2D linear PDE elimination equation and Option 1
(`linearHeat2DStage3Opt1`) whenever `τ ≠ 0` and `1 + γ * τ * (2 * D - 1) ≠ 0`. -/
theorem linearHeat2DStage3Opt1_iff
    {γ α1 α2 β1 β2 C D τ un u1 u2 u3 ux0 ux1 uy0 uy1 ut1 ut2 ut3 : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + γ * τ * (2 * D - 1) ≠ 0) :
    (u3 - un) / τ = (1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 -
        γ * (2 * D - 1) * (u3 - un) +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
        (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0) - C * (uy1 - uy0) ↔
      u3 = linearHeat2DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 uy0 uy1 ut1 ut2 ut3 := by
  rw [linearHeat2DStage3Opt1_apply, ← linear_stage_solve_iff hτ hden]
  ring_nf

/-- Exact correspondence between Appendix C Option 2 and Repaired Algorithm 3 (`k = 2`) with
`calvo3Tableau`: Stage 1 agrees identically, while Stages 2 and 3 match up to the explicit
$\mathcal{O}(\tau^3)$ reaction-derivative cross-terms dropped in Appendix C.2–C.3 (and coincide
identically when $2D = 1$ or $C = 0$). -/
theorem linearHeat2D_alg3_eq
    (C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 ut2 ut3 : ℝ) :
    let utDeriv0 : ℕ → ℝ := fun r ↦ if r = 0 then un else ut0
    let ξOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ ux uy u ↦ C * ux + C * uy + (2 * D - 1) * u
    let ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ uxx uyx ux ↦ C * uxx + C * uyx + (2 * D - 1) * ux
    let ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ uxy uyy uy ↦ C * uxy + C * uyy + (2 * D - 1) * uy
    let ψxHat : Fin 4 → ℝ := fun _ ↦ D * uxxx0 + D * uyyx0
    let ψyHat : Fin 4 → ℝ := fun _ ↦ D * uxxy0 + D * uyyy0
    let uAlg : Fin 4 → ℝ := alg3StageU 2 calvo3Tableau ux0 uy0 utDeriv0 ![ut0, ut1, ut2, ut3]
      (fun _ ↦ uxx0) (fun _ ↦ uyx0) (fun _ ↦ uxy0) (fun _ ↦ uyy0) ψxHat ψyHat
      (fun j _ ↦ ψxHat j) (fun j _ ↦ ψyHat j) ξOp ξxOp ξyOp τ
    let ux1 := linearHeat2DStage1Ux dirk3Nu C D τ ux0 uxx0 uyx0 uxxx0 uyyx0
    let uy1 := linearHeat2DStage1Uy dirk3Nu C D τ uy0 uxy0 uyy0 uxxy0 uyyy0
    uAlg 1 = linearHeat2DStage1Opt2 dirk3Nu C D τ un ux0 uy0 uxx0 uyx0 uxy0 uyy0
      uxxx0 uyyx0 uxxy0 uyyy0 ut0 ut1 ∧
    uAlg 2 - linearHeat2DStage2Opt2 dirk3Nu calvo3Alpha1 C D τ un (uAlg 1)
        ux0 ux1 uy0 uy1 ut0 ut1 ut2 =
      -C * dirk3Nu * calvo3Alpha1 * (2 * D - 1) * τ ^ 2 * ((ux1 - ux0) + (uy1 - uy0)) ∧
    uAlg 3 - linearHeat2DStage3Opt2 dirk3Nu calvo3Alpha1 calvo3Alpha2 dirk3Beta1 dirk3Beta2
        C D τ un (uAlg 1) (uAlg 2) ux0 ux1 uy0 uy1 ut0 ut1 ut2 ut3 =
      -C * dirk3Nu * (2 * D - 1) * τ ^ 2 *
        ((1 - calvo3Alpha2) * ((ux1 - ux0) + (uy1 - uy0)) +
          calvo3Alpha2 * (((1 + dirk3Nu) / 2) * ((ux1 - ux0) + (uy1 - uy0)) / dirk3Nu +
            calvo3Alpha1 * (2 * D - 1) * τ * ((ux1 - ux0) + (uy1 - uy0)))) := by
  intro utDeriv0 ξOp ξxOp ξyOp ψxHat ψyHat uAlg ux1 uy1
  have hps : ∀ (c : ℝ) (j : Fin 4), j.1 ≠ 0 →
      alg2StagePsix 2 calvo3Tableau (fun _ ↦ c) (fun _ _ ↦ c) τ j = c := fun c j hj ↦ by
    rw [alg2StagePsix_apply_pos (hi := hj), show 2 - 1 = 1 by rfl, algTaylor_one]
  have huh : ∀ i : Fin 4, i.1 ≠ 0 →
      alg3StageUh 2 calvo3Tableau utDeriv0 τ i = un + ut0 * (calvo3Tableau.explicit.nodes i * τ) :=
    fun i hi ↦ by
      rw [alg3StageUh_apply, alg1StageUh_apply_pos (hi := hi), algTaylor_two]
      change (if (0 : ℕ) = 0 then un else ut0) + (if (1 : ℕ) = 0 then un else ut0) * _ = _
      simp [mul_comm]
  have hdir1 : ∀ (u0 a b : ℝ) (ψ : ℝ) (op : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ n u1 u2 u3, op n u1 u2 u3 = C * u1 + C * u2 + (2 * D - 1) * u3) →
      let ux := alg3StageUx 2 calvo3Tableau u0 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ψ)
        (fun _ _ ↦ ψ) op τ
      ux 1 = u0 + dirk3Nu * τ * (C * a + C * b + (2 * D - 1) * u0 + ψ) ∧
      ux 2 = u0 + ((1 + dirk3Nu) / 2) * (ux 1 - u0) / dirk3Nu +
        calvo3Alpha1 * (2 * D - 1) * τ * (ux 1 - u0) ∧
      ux 3 = u0 + (ux 1 - u0) / dirk3Nu + τ * (2 * D - 1) *
        ((1 - calvo3Alpha2) * (ux 1 - u0) + calvo3Alpha2 * (ux 2 - u0)) := by
    intro u0 a b ψ op hop ux
    have h1 : ux 1 = u0 + dirk3Nu * τ * (C * a + C * b + (2 * D - 1) * u0 + ψ) := by
      dsimp only [ux]
      rw [alg3StageUx_apply_pos (i := 1) (hi := by decide),
        show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide, Finset.sum_singleton,
        Finset.sum_singleton, hps _ 1 (by decide)]
      simp only [alg3StageUx_zero, calvo3Tableau_explicit_matrix_one_zero,
        calvo3Tableau_implicit_matrix_one_zero, calvo3Tableau_implicit_matrix_one_one, hop]
      ring
    have h2 : ux 2 = u0 + ((1 + dirk3Nu) / 2) * (ux 1 - u0) / dirk3Nu +
        calvo3Alpha1 * (2 * D - 1) * τ * (ux 1 - u0) := by
      have h1' := h1
      dsimp only [ux] at h1' ⊢
      rw [alg3StageUx_apply_pos (i := 2) (hi := by decide),
        show Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton, hps _ 2 (by decide)]
      simp only [alg3StageUx_zero, h1', calvo3Tableau_explicit_matrix_two_zero,
        calvo3Tableau_explicit_matrix_two_one, calvo3Tableau_implicit_matrix_two_zero,
        calvo3Tableau_implicit_matrix_two_one, calvo3Tableau_implicit_matrix_two_two, hop]
      field_simp [dirk3Nu_ne_zero]; ring
    have h3 : ux 3 = u0 + (ux 1 - u0) / dirk3Nu + τ * (2 * D - 1) *
        ((1 - calvo3Alpha2) * (ux 1 - u0) + calvo3Alpha2 * (ux 2 - u0)) := by
      have h1' := h1
      have h2' := h2
      dsimp only [ux] at h1' h2' ⊢
      rw [alg3StageUx_apply_pos (i := 3) (hi := by decide),
        show Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hps _ 3 (by decide)]
      simp only [alg3StageUx_zero, h1', h2', calvo3Tableau_explicit_matrix_three_zero,
        calvo3Tableau_explicit_matrix_three_one, calvo3Tableau_explicit_matrix_three_two,
        calvo3Tableau_implicit_matrix_three_zero, calvo3Tableau_implicit_matrix_three_one,
        calvo3Tableau_implicit_matrix_three_two, calvo3Tableau_implicit_matrix_three_three, hop]
      have hbeta : dirk3Beta1 = 1 - dirk3Beta2 - dirk3Nu := by
        linarith [dirk3Beta1_add_beta2_add_nu]
      rw [hbeta]; field_simp [dirk3Nu_ne_zero]; ring
    exact ⟨h1, h2, h3⟩
  obtain ⟨hx1, hx2, hx3⟩ := hdir1 ux0 uxx0 uyx0 (D * uxxx0 + D * uyyx0) ξxOp fun _ _ _ _ ↦ rfl
  obtain ⟨hy1, hy2, hy3⟩ := hdir1 uy0 uxy0 uyy0 (D * uxxy0 + D * uyyy0) ξyOp fun _ _ _ _ ↦ rfl
  have hx1_eq : alg3StageUx 2 calvo3Tableau ux0 (fun _ ↦ uxx0) (fun _ ↦ uyx0) ψxHat
      (fun j _ ↦ ψxHat j) ξxOp τ 1 = ux1 := by
    dsimp only [ux1]; rw [hx1, linearHeat2DStage1Ux_apply]; ring
  have hy1_eq : alg3StageUy 2 calvo3Tableau uy0 (fun _ ↦ uxy0) (fun _ ↦ uyy0) ψyHat
      (fun j _ ↦ ψyHat j) ξyOp τ 1 = uy1 := by
    dsimp only [uy1]; rw [alg3StageUy_def, hy1, linearHeat2DStage1Uy_apply]; ring
  have hy2_eq : alg3StageUy 2 calvo3Tableau uy0 (fun _ ↦ uxy0) (fun _ ↦ uyy0) ψyHat
      (fun j _ ↦ ψyHat j) ξyOp τ 2 = uy0 + ((1 + dirk3Nu) / 2) * (uy1 - uy0) / dirk3Nu +
        calvo3Alpha1 * (2 * D - 1) * τ * (uy1 - uy0) := by
    rw [alg3StageUy_def, hy2, ← alg3StageUy_def, hy1_eq]
  have hy3_eq : alg3StageUy 2 calvo3Tableau uy0 (fun _ ↦ uxy0) (fun _ ↦ uyy0) ψyHat
      (fun j _ ↦ ψyHat j) ξyOp τ 3 = uy0 + (uy1 - uy0) / dirk3Nu + τ * (2 * D - 1) *
        ((1 - calvo3Alpha2) * (uy1 - uy0) + calvo3Alpha2 * (alg3StageUy 2 calvo3Tableau uy0
          (fun _ ↦ uxy0) (fun _ ↦ uyy0) ψyHat (fun j _ ↦ ψyHat j) ξyOp τ 2 - uy0)) := by
    rw [alg3StageUy_def, hy3, ← alg3StageUy_def, hy1_eq, alg3StageUy_def]
  have hu1_eq : uAlg 1 = un + dirk3Nu * τ * ((C * ux0 + C * uy0 + (2 * D - 1) * un) +
      (ut1 - (C * ux1 + C * uy1 + (2 * D - 1) * (un + dirk3Nu * τ * ut0)))) := by
    dsimp only [uAlg]
    rw [alg3StageU_apply_pos (i := 1) (hi := by decide),
      show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide,
      show Finset.univ.filter (· ≤ (1 : Fin 4)) = {0, 1} by decide,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg3StageXi_apply, alg3StageUx_zero, alg3StageUy_zero, alg3StageUh_apply,
      alg1StageUh_zero, hx1_eq, hy1_eq, calvo3Tableau_explicit_matrix_one_zero,
      calvo3Tableau_implicit_matrix_one_zero, calvo3Tableau_implicit_matrix_one_one]
    rw [← alg3StageUh_apply, huh 1 (by decide), calvo3Tableau_explicit_nodes_one]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl, show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl]
    ring
  have hu2_eq : uAlg 2 = un + τ * (((1 + dirk3Nu) / 2 - calvo3Alpha1) *
        (C * ux0 + C * uy0 + (2 * D - 1) * un) +
      calvo3Alpha1 * (C * ux1 + C * uy1 + (2 * D - 1) * (un + dirk3Nu * τ * ut0)) +
      ((1 - dirk3Nu) / 2) * (ut1 - (C * ux1 + C * uy1 + (2 * D - 1) * (un + dirk3Nu * τ * ut0))) +
      dirk3Nu * (ut2 - (C * (ux0 + ((1 + dirk3Nu) / 2) * (ux1 - ux0) / dirk3Nu +
          calvo3Alpha1 * (2 * D - 1) * τ * (ux1 - ux0)) +
        C * (uy0 + ((1 + dirk3Nu) / 2) * (uy1 - uy0) / dirk3Nu +
          calvo3Alpha1 * (2 * D - 1) * τ * (uy1 - uy0)) +
        (2 * D - 1) * (un + (1 + dirk3Nu) / 2 * τ * ut0)))) := by
    dsimp only [uAlg]
    rw [alg3StageU_apply_pos (i := 2) (hi := by decide),
      show Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} by decide,
      show Finset.univ.filter (· ≤ (2 : Fin 4)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg3StageXi_apply, alg3StageUx_zero, alg3StageUy_zero, alg3StageUh_apply,
      alg1StageUh_zero, hx1_eq, hy1_eq, hy2_eq, calvo3Tableau_explicit_matrix_two_zero,
      calvo3Tableau_explicit_matrix_two_one, calvo3Tableau_implicit_matrix_two_zero,
      calvo3Tableau_implicit_matrix_two_one, calvo3Tableau_implicit_matrix_two_two]
    rw [hx2, hx1_eq, ← alg3StageUh_apply, ← alg3StageUh_apply, huh 1 (by decide), huh 2 (by decide),
      calvo3Tableau_explicit_nodes_one, calvo3Tableau_explicit_nodes_two]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl, show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl,
      show ![ut0, ut1, ut2, ut3] 2 = ut2 from rfl]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hu1_eq, linearHeat2DStage1Opt2_apply]
    dsimp only [ux1, uy1]
    simp only [linearHeat2DStage1Ux_apply, linearHeat2DStage1Uy_apply]; ring
  · rw [hu2_eq, linearHeat2DStage2Opt2_apply, hu1_eq]
    field_simp [dirk3Nu_ne_zero]; ring
  · have hbeta : dirk3Beta1 = 1 - dirk3Beta2 - dirk3Nu := by linarith [dirk3Beta1_add_beta2_add_nu]
    dsimp only [uAlg]
    rw [alg3StageU_apply_pos (i := 3) (hi := by decide),
      show Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} by decide,
      show Finset.univ.filter (· ≤ (3 : Fin 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg3StageXi_apply, alg3StageUx_zero, alg3StageUy_zero, alg3StageUh_apply,
      alg1StageUh_zero, hx1_eq, hy1_eq, hy3_eq, calvo3Tableau_explicit_matrix_three_zero,
      calvo3Tableau_explicit_matrix_three_one, calvo3Tableau_explicit_matrix_three_two,
      calvo3Tableau_implicit_matrix_three_zero, calvo3Tableau_implicit_matrix_three_one,
      calvo3Tableau_implicit_matrix_three_two, calvo3Tableau_implicit_matrix_three_three]
    rw [hx3, hx2, hx1_eq, hy2_eq, ← alg3StageUh_apply, ← alg3StageUh_apply, ← alg3StageUh_apply,
      huh 1 (by decide), huh 2 (by decide), huh 3 (by decide), calvo3Tableau_explicit_nodes_one,
      calvo3Tableau_explicit_nodes_two, calvo3Tableau_explicit_nodes_three]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl, show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl,
      show ![ut0, ut1, ut2, ut3] 2 = ut2 from rfl, show ![ut0, ut1, ut2, ut3] 3 = ut3 from rfl]
    have hu1' := hu1_eq
    have hu2' := hu2_eq
    dsimp only [uAlg, utDeriv0, ξOp] at hu1' hu2'
    rw [linearHeat2DStage3Opt2_apply, hu1', hu2', hbeta]
    field_simp [dirk3Nu_ne_zero]; ring

end AppendixC

/-! ### 2. Section 5.3 & Appendix C.4: Corner FD Bridges, Readout, and SW Corner Erratum -/

section Section53AndCorners

private lemma fdForward2_trig_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (pt c : ℝ)
    (hc : c ≠ 0) (d2 : ℝ) (hd2 : iteratedDeriv 2 g pt = d2) :
    (fun τ : ℝ ↦ fdForward2 (c * τ) g pt - d2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have ht : Tendsto (fun τ : ℝ ↦ c * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_nhds2D 0 c).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hc h⟩
  have hO := (fdForward2_sub_iteratedDeriv_two_isBigO hg pt).comp_tendsto ht
  rw [hd2] at hO
  exact hO.trans ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) _).const_mul_left c)

private lemma fdForward2_convHeat2D_uxxx_isBigO (A C D x y t₀ c cx : ℝ) (hcx : cx ≠ 0) :
    (fun τ ↦ D * fdForward2 (cx * τ)
        (fun x' ↦ curriedPartialX (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x' y) x -
      D * (-A * Real.exp (-(t₀ + c * τ)) * Real.cos (x + C * (t₀ + c * τ)) *
        Real.cos (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun _ ↦ (1 : ℝ)) := by
    have h1 := continuous_comp_isBigO_one2D (l := 𝓝[≠] 0)
      (by fun_prop : Continuous fun t ↦ Real.exp (-t)) t₀ c nhdsWithin_le_nhds
    have h2 := continuous_comp_isBigO_one2D (l := 𝓝[≠] 0) Real.continuous_cos (y + C * t₀)
      (C * c) nhdsWithin_le_nhds
    refine ((h1.const_mul_left A).mul h2).congr (fun _ ↦ by ring_nf) (fun _ ↦ by ring)
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have hfd1 := fdForward2_trig_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun x' ↦ Real.cos (x' + C * t₀))) x cx hcx
    (-Real.cos (x + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) x,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp)
  have hfd2 := fdForward2_trig_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun x' ↦ Real.sin (x' + C * t₀))) x cx hcx
    (-Real.sin (x + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) x,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp)
  refine ((hbd.mul ((hcos.mul hfd1).sub (hsin.mul hfd2))).const_mul_left D).congr
    (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hx : ∀ x' : ℝ, curriedPartialX (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x' y =
      A * Real.exp (-(t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ)) *
        Real.cos (x' + C * (t₀ + c * τ)) := fun x' ↦ by
    rw [curriedPartialX_convHeat2DSol]; ring
  have hsp : ∀ x' : ℝ, Real.cos (x' + C * (t₀ + c * τ)) = Real.cos (C * c * τ) *
      Real.cos (x' + C * t₀) - Real.sin (C * c * τ) * Real.sin (x' + C * t₀) := fun x' ↦ by
    rw [show x' + C * (t₀ + c * τ) = (x' + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
  simp_rw [fdForward2_apply, hx, hsp]; ring

private lemma fdForward2_convHeat2D_uyyy_isBigO (A C D x y t₀ c cy : ℝ) (hcy : cy ≠ 0) :
    (fun τ ↦ D * fdForward2 (cy * τ)
        (fun y' ↦ curriedPartialY (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x y') y -
      D * (A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ)) *
        Real.sin (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun _ ↦ (1 : ℝ)) := by
    have h1 := continuous_comp_isBigO_one2D (l := 𝓝[≠] 0)
      (by fun_prop : Continuous fun t ↦ Real.exp (-t)) t₀ c nhdsWithin_le_nhds
    have h2 := continuous_comp_isBigO_one2D (l := 𝓝[≠] 0) Real.continuous_sin (x + C * t₀)
      (C * c) nhdsWithin_le_nhds
    refine ((h1.const_mul_left A).mul h2).congr (fun _ ↦ by ring_nf) (fun _ ↦ by ring)
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have hfd1 := fdForward2_trig_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun y' ↦ Real.sin (y' + C * t₀))) y cy hcy
    (-Real.sin (y + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) y,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp)
  have hfd2 := fdForward2_trig_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun y' ↦ Real.cos (y' + C * t₀))) y cy hcy
    (-Real.cos (y + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) y,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp)
  refine ((hbd.mul ((hcos.mul hfd1).add (hsin.mul hfd2))).const_mul_left (-D)).congr
    (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hy : ∀ y' : ℝ, curriedPartialY (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x y' =
      -(A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ))) *
        Real.sin (y' + C * (t₀ + c * τ)) := fun y' ↦ by
    rw [curriedPartialY_convHeat2DSol]; ring
  have hsp : ∀ y' : ℝ, Real.sin (y' + C * (t₀ + c * τ)) = Real.cos (C * c * τ) *
      Real.sin (y' + C * t₀) + Real.sin (C * c * τ) * Real.cos (y' + C * t₀) := fun y' ↦ by
    rw [show y' + C * (t₀ + c * τ) = (y' + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
  simp_rw [fdForward2_apply, hy, hsp]; ring

private lemma fdMixedSWCorner_sep_isBigO {fx gy : ℝ → ℝ}
    (hfx : ContDiff ℝ 4 fx) (hgy : ContDiff ℝ 4 gy) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun τ : ℝ ↦ fdMixedSWCorner (cx * τ) (cy * τ) (fun a b ↦ fx a * gy b) x y -
      deriv fx x * deriv gy y) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hF : ContDiff ℝ 4 (Function.uncurry fun a b ↦ fx a * gy b) :=
    (hfx.comp contDiff_fst).mul (hgy.comp contDiff_snd)
  have h2to1 : (fun τ : ℝ ↦ τ ^ 2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, sq, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg τ) hτ.le
  have hO := (fdMixedSWCorner_sub_mixedDeriv_isBigO hF hcx hcy x y).trans h2to1
  have hd : deriv (fun x' ↦ deriv (fun b ↦ fx x' * gy b) y) x = deriv fx x * deriv gy y := by
    have h1 : ∀ x', deriv (fun b ↦ fx x' * gy b) y = fx x' * deriv gy y := fun x' ↦
      (((hgy.differentiable (by decide) y).hasDerivAt).const_mul (fx x')).deriv
    simp_rw [h1]
    exact (((hfx.differentiable (by decide) x).hasDerivAt).mul_const (deriv gy y)).deriv
  rwa [← hd]

private lemma fdMixedSWCorner_convHeat2D_trig_isBigO (C x y t₀ c cx cy : ℝ)
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) :
    (fun τ ↦ fdMixedSWCorner (cx * τ) (cy * τ)
        (fun a b ↦ Real.sin (a + C * (t₀ + c * τ)) * Real.sin (b + C * (t₀ + c * τ))) x y -
      Real.cos (x + C * (t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) ∧
    (fun τ ↦ fdMixedSWCorner (cx * τ) (cy * τ)
        (fun a b ↦ Real.cos (a + C * (t₀ + c * τ)) * Real.cos (b + C * (t₀ + c * τ))) x y -
      Real.sin (x + C * (t₀ + c * τ)) * Real.sin (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one2D Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  let sX := fun a ↦ Real.sin (a + C * t₀)
  let cX := fun a ↦ Real.cos (a + C * t₀)
  let sY := fun b ↦ Real.sin (b + C * t₀)
  let cY := fun b ↦ Real.cos (b + C * t₀)
  have hss := fdMixedSWCorner_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 sY) hcx hcy x y
  have hsc := fdMixedSWCorner_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 cY) hcx hcy x y
  have hcs := fdMixedSWCorner_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 sY) hcx hcy x y
  have hcc := fdMixedSWCorner_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 cY) hcx hcy x y
  have hdsX : deriv sX x = Real.cos (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcX : deriv cX x = -Real.sin (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hdsY : deriv sY y = Real.cos (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcY : deriv cY y = -Real.sin (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hspA : ∀ a τ, Real.sin (a + C * (t₀ + c * τ)) =
      Real.cos (C * c * τ) * sX a + Real.sin (C * c * τ) * cX a := fun a τ ↦ by
    rw [show a + C * (t₀ + c * τ) = (a + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
  have hcpA : ∀ a τ, Real.cos (a + C * (t₀ + c * τ)) =
      Real.cos (C * c * τ) * cX a - Real.sin (C * c * τ) * sX a := fun a τ ↦ by
    rw [show a + C * (t₀ + c * τ) = (a + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
  refine ⟨?_, ?_⟩
  · have hO := (((hcos.mul hcos).mul hss).add ((hcos.mul hsin).mul hsc)).add
      (((hsin.mul hcos).mul hcs).add ((hsin.mul hsin).mul hcc))
    refine hO.congr (fun τ ↦ ?_) (fun _ ↦ by ring)
    simp only [fdMixedSWCorner_apply, hspA _ τ, hcpA x τ, hcpA y τ, hdsX, hdcX, hdsY, hdcY]
    dsimp only [sX, cX, sY, cY]; ring
  · have hO := (((hcos.mul hcos).mul hcc).sub ((hcos.mul hsin).mul hcs)).sub
      (((hsin.mul hcos).mul hsc).sub ((hsin.mul hsin).mul hss))
    refine hO.congr (fun τ ↦ ?_) (fun _ ↦ by ring)
    simp only [fdMixedSWCorner_apply, hcpA _ τ, hspA x τ, hspA y τ, hdsX, hdcX, hdsY, hdcY]
    dsimp only [sX, cX, sY, cY]; ring

private lemma fdMixedSWCorner_convHeat2D_uxyy_isBigO (A C D x y t₀ c cx cy : ℝ)
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) :
    (fun τ ↦ D * fdMixedSWCorner (cx * τ) (cy * τ)
        (fun a b ↦ curriedPartialY (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b) x y -
      D * (-A * Real.exp (-(t₀ + c * τ)) * Real.cos (x + C * (t₀ + c * τ)) *
        Real.cos (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    (continuous_comp_isBigO_one2D (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds).const_mul_left A
  refine ((hbd.mul
    (fdMixedSWCorner_convHeat2D_trig_isBigO C x y t₀ c cx cy hcx hcy).1).const_mul_left
    (-D)).congr (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hy : ∀ a b : ℝ, curriedPartialY (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b =
      -(A * Real.exp (-(t₀ + c * τ))) *
        (Real.sin (a + C * (t₀ + c * τ)) * Real.sin (b + C * (t₀ + c * τ))) := fun a b ↦ by
    rw [curriedPartialY_convHeat2DSol]; ring
  simp only [fdMixedSWCorner_apply, hy]; ring

private lemma fdMixedSWCorner_convHeat2D_uxxy_isBigO (A C D x y t₀ c cx cy : ℝ)
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) :
    (fun τ ↦ D * fdMixedSWCorner (cx * τ) (cy * τ)
        (fun a b ↦ curriedPartialX (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b) x y -
      D * (A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ)) *
        Real.sin (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    (continuous_comp_isBigO_one2D (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds).const_mul_left A
  refine ((hbd.mul
    (fdMixedSWCorner_convHeat2D_trig_isBigO C x y t₀ c cx cy hcx hcy).2).const_mul_left
    D).congr (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hx : ∀ a b : ℝ, curriedPartialX (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b =
      A * Real.exp (-(t₀ + c * τ)) *
        (Real.cos (a + C * (t₀ + c * τ)) * Real.cos (b + C * (t₀ + c * τ))) := fun a b ↦ by
    rw [curriedPartialX_convHeat2DSol]; ring
  simp only [fdMixedSWCorner_apply, hx]; ring

/-- Mixed spatial derivative $\partial_y \partial_x u = u_{yx}$ of `convHeat2DSol A C`. -/
noncomputable def convHeat2DUyx (A C x y t : ℝ) : ℝ :=
  -(A * Real.exp (-t) * Real.cos (x + C * t) * Real.sin (y + C * t))

lemma convHeat2DUyx_def (A C x y : ℝ) :
    convHeat2DUyx A C x y =
      fun t ↦ -(A * Real.exp (-t) * Real.cos (x + C * t) * Real.sin (y + C * t)) := rfl

@[simp, grind =] lemma convHeat2DUyx_apply (A C x y t : ℝ) :
    convHeat2DUyx A C x y t =
      -(A * Real.exp (-t) * Real.cos (x + C * t) * Real.sin (y + C * t)) := rfl

/-- Exact horizontal third-order diffusive trace $\psi_x = D(u_{xxx} + u_{yyx})$ on
`convHeat2DSol A C`. -/
noncomputable def convHeat2DPsiX (A C D x y t : ℝ) : ℝ :=
  D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) +
    D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t))

lemma convHeat2DPsiX_def (A C D x y : ℝ) :
    convHeat2DPsiX A C D x y = fun t ↦
      D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) +
        D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) := rfl

@[simp, grind =] lemma convHeat2DPsiX_apply (A C D x y t : ℝ) :
    convHeat2DPsiX A C D x y t =
      D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) +
        D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) := rfl

/-- Exact vertical third-order diffusive trace $\psi_y = D(u_{xxy} + u_{yyy})$ on
`convHeat2DSol A C`. -/
noncomputable def convHeat2DPsiY (A C D x y t : ℝ) : ℝ :=
  D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) +
    D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t))

lemma convHeat2DPsiY_def (A C D x y : ℝ) :
    convHeat2DPsiY A C D x y = fun t ↦
      D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) +
        D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) := rfl

@[simp, grind =] lemma convHeat2DPsiY_apply (A C D x y t : ℝ) :
    convHeat2DPsiY A C D x y t =
      D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) +
        D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) := rfl

/-- Explicit operator $\xi(u_x, u_y, u) = C u_x + C u_y + (2D - 1) u$ (and its spatial
derivatives $\xi_x$, $\xi_y$) for the 2D linear convective heat equation
(`\eqref{eq:pdeHeat2d}`). -/
def linearHeat2DXiOp (C D : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ :=
  fun _ a b c ↦ C * a + C * b + (2 * D - 1) * c

lemma linearHeat2DXiOp_def (C D : ℝ) :
    linearHeat2DXiOp C D = fun _ a b c ↦ C * a + C * b + (2 * D - 1) * c := rfl

@[simp, grind =] lemma linearHeat2DXiOp_apply (C D : ℝ) (n : ℕ) (a b c : ℝ) :
    linearHeat2DXiOp C D n a b c = C * a + C * b + (2 * D - 1) * c := rfl

private lemma alg3_u_convHeat2DSol_of_approx_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (A C D x y t₀ : ℝ)
    (ψxFD ψyFD : ℝ → Fin (s + 1) → ℝ)
    (hψxFD : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxFD τ j - convHeat2DPsiX A C D x y (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0]
        (fun τ ↦ τ))
    (hψyFD : ∀ j : Fin (s + 1),
      (fun τ ↦ ψyFD τ j - convHeat2DPsiY A C D x y (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0]
        (fun τ ↦ τ))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageU 2 T (curriedPartialX (fun a b ↦ convHeat2DSol A C a b t₀) x y)
        (curriedPartialY (fun a b ↦ convHeat2DSol A C a b t₀) x y)
        (fun r ↦ iteratedDeriv r (convHeat2DSol A C x y) t₀)
        (fun j ↦ deriv (convHeat2DSol A C x y) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ -(convHeat2DSol A C x y (t₀ + T.explicit.nodes j * τ)))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ -(convHeat2DSol A C x y (t₀ + T.explicit.nodes j * τ)))
        (ψxFD τ) (ψyFD τ)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y) (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y) (t₀ + T.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D T (curriedPartialX (fun a b ↦ convHeat2DSol A C a b t₀) x y)
        (curriedPartialY (fun a b ↦ convHeat2DSol A C a b t₀) x y) (convHeat2DSol A C x y)
        (fun t ↦ -(convHeat2DSol A C x y t)) (convHeat2DUyx A C x y)
        (convHeat2DUyx A C x y) (fun t ↦ -(convHeat2DSol A C x y t))
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
  let u := convHeat2DSol A C
  let ux0 := curriedPartialX (fun a b ↦ u a b t₀) x y
  let uy0 := curriedPartialY (fun a b ↦ u a b t₀) x y
  let uxx : ℝ → ℝ := fun t ↦ -u x y t
  let uyx := convHeat2DUyx A C x y
  let ψx := convHeat2DPsiX A C D x y
  let ψy := convHeat2DPsiY A C D x y
  have huCont : ContDiff ℝ 2 (u x y) := by
    have h : u x y = fun t' ↦ A * Real.exp (-t') * Real.sin (x + C * t') * Real.cos (y + C * t') :=
      rfl
    rw [h]; fun_prop
  have huxxCont : ContDiff ℝ 1 uxx := by
    have h : uxx = fun t' ↦ -(A * Real.exp (-t') * Real.sin (x + C * t') * Real.cos (y + C * t')) :=
      rfl
    rw [h]; fun_prop
  have huyxCont : ContDiff ℝ 1 uyx := by simp only [uyx, convHeat2DUyx_def]; fun_prop
  have hψxCont : ContDiff ℝ 1 ψx := by simp only [ψx, convHeat2DPsiX_def]; fun_prop
  have hψyCont : ContDiff ℝ 1 ψy := by simp only [ψy, convHeat2DPsiY_def]; fun_prop
  have hlin3 : ∀ α₀ β₀ γ₀, ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - α₀| < R → |a₂ - α₀| < R → |b₁ - β₀| < R → |b₂ - β₀| < R →
      |c₁ - γ₀| < R → |c₂ - γ₀| < R →
      |linearHeat2DXiOp C D j a₁ b₁ c₁ - linearHeat2DXiOp C D j a₂ b₂ c₂| ≤
        L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := fun _ _ _ ↦
    ⟨1, zero_lt_one, max |C| |2 * D - 1|, fun _ _ a₁ a₂ b₁ b₂ c₁ c₂ _ _ _ _ _ _ ↦ by
      rw [linearHeat2DXiOp_apply, linearHeat2DXiOp_apply,
        show (C * a₁ + C * b₁ + (2 * D - 1) * c₁) - (C * a₂ + C * b₂ + (2 * D - 1) * c₂) =
          C * (a₁ - a₂) + C * (b₁ - b₂) + (2 * D - 1) * (c₁ - c₂) by ring]
      calc |C * (a₁ - a₂) + C * (b₁ - b₂) + (2 * D - 1) * (c₁ - c₂)|
            ≤ |C| * |a₁ - a₂| + |C| * |b₁ - b₂| + |2 * D - 1| * |c₁ - c₂| :=
              ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
                (by rw [abs_mul, abs_mul, abs_mul])
        _ ≤ max |C| |2 * D - 1| * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := by
            rw [mul_add, mul_add]
            gcongr <;> [exact le_max_left _ _; exact le_max_left _ _; exact le_max_right _ _]⟩
  exact alg3_u_taylor_isBigO_of_filter (k := 2) (by norm_num) T hc0E nhdsWithin_le_nhds t₀ ux0 uy0
    huCont huxxCont huyxCont huyxCont huxxCont hψxCont hψyCont _ _ _ _ ψxFD ψyFD
    (fun _ ↦ (Asymptotics.isBigO_zero _ _).congr_left fun _ ↦ (sub_self _).symm)
    (fun _ ↦ (Asymptotics.isBigO_zero _ _).congr_left fun _ ↦ (sub_self _).symm)
    (fun _ ↦ (Asymptotics.isBigO_zero _ _).congr_left fun _ ↦ (sub_self _).symm)
    (fun _ ↦ (Asymptotics.isBigO_zero _ _).congr_left fun _ ↦ (sub_self _).symm)
    (fun j ↦ (hψxFD j).congr_right fun τ ↦ (pow_one τ).symm)
    (fun j ↦ (hψyFD j).congr_right fun τ ↦ (pow_one τ).symm)
    (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D)
    (hlin3 ux0 uy0 (u x y t₀)) (hlin3 (uxx t₀) (uyx t₀) ux0)
    (hlin3 (uyx t₀) (uxx t₀) uy0) i

/-- End-to-end 2D $\mathcal{O}(\tau^3)$ stage output bridge at the south-west corner on
`convHeat2DSol A C` ($k = 2$), using `fdForward2` ($u_{xxx}$,
$u_{yyy}$) and `fdMixedSWCorner` ($u_{yyx}$, $u_{xxy}$). -/
theorem alg3_u_convHeat2DSol_swCorner_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (A C D x y t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin (s + 1)) :
    let u := convHeat2DSol A C
    let ux0 := curriedPartialX (fun a b ↦ u a b t₀) x y
    let uy0 := curriedPartialY (fun a b ↦ u a b t₀) x y
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdForward2 (lam * τ)
        (fun x' ↦ curriedPartialX (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x' y) x +
      D * fdMixedSWCorner (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialY (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y
    let ψyFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdMixedSWCorner (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialX (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y +
      D * fdForward2 (lam * τ)
        (fun y' ↦ curriedPartialY (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x y') y
    (fun τ : ℝ ↦ alg3StageU 2 T ux0 uy0 (fun r ↦ iteratedDeriv r (u x y) t₀)
        (fun j ↦ deriv (u x y) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ -(u x y (t₀ + T.explicit.nodes j * τ)))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ -(u x y (t₀ + T.explicit.nodes j * τ)))
        (ψxFD τ) (ψyFD τ)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y) (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y) (t₀ + T.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D T ux0 uy0 (u x y) (fun t ↦ -u x y t)
        (convHeat2DUyx A C x y) (convHeat2DUyx A C x y) (fun t ↦ -u x y t)
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
  refine alg3_u_convHeat2DSol_of_approx_isBigO T hc0E A C D x y t₀ _ _ (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact ((fdForward2_convHeat2D_uxxx_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam).add
      (fdMixedSWCorner_convHeat2D_uxyy_isBigO A C D x y t₀ (T.implicit.nodes j) lam lam hlam hlam)
      ).congr (fun _ ↦ by simp only [convHeat2DPsiX_apply]; ring) (fun _ ↦ rfl)
  · exact ((fdMixedSWCorner_convHeat2D_uxxy_isBigO A C D x y t₀ (T.implicit.nodes j) lam lam hlam
      hlam).add
      (fdForward2_convHeat2D_uyyy_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam)).congr
        (fun _ ↦ by simp only [convHeat2DPsiY_apply]; ring) (fun _ ↦ rfl)

/-- End-to-end 2D $\mathcal{O}(\tau^3)$ stage output bridge at the south-east corner on
`convHeat2DSol A C` ($k = 2$), using `fdBackward2` ($u_{xxx}$),
`fdForward2` ($u_{yyy}$), and `fdMixedSECorner`
($u_{yyx}$, $u_{xxy}$). -/
theorem alg3_u_convHeat2DSol_seCorner_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (A C D x y t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin (s + 1)) :
    let u := convHeat2DSol A C
    let ux0 := curriedPartialX (fun a b ↦ u a b t₀) x y
    let uy0 := curriedPartialY (fun a b ↦ u a b t₀) x y
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdBackward2 (lam * τ)
        (fun x' ↦ curriedPartialX (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x' y) x +
      D * fdMixedSECorner (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialY (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y
    let ψyFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdMixedSECorner (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialX (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y +
      D * fdForward2 (lam * τ)
        (fun y' ↦ curriedPartialY (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x y') y
    (fun τ : ℝ ↦ alg3StageU 2 T ux0 uy0 (fun r ↦ iteratedDeriv r (u x y) t₀)
        (fun j ↦ deriv (u x y) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ -(u x y (t₀ + T.explicit.nodes j * τ)))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ -(u x y (t₀ + T.explicit.nodes j * τ)))
        (ψxFD τ) (ψyFD τ)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y) (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y) (t₀ + T.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D T ux0 uy0 (u x y) (fun t ↦ -u x y t)
        (convHeat2DUyx A C x y) (convHeat2DUyx A C x y) (fun t ↦ -u x y t)
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
  have hnlam : -lam ≠ 0 := neg_ne_zero.mpr hlam
  refine alg3_u_convHeat2DSol_of_approx_isBigO T hc0E A C D x y t₀ _ _ (fun j ↦ ?_) (fun j ↦ ?_) i
  · refine (((fdForward2_convHeat2D_uxxx_isBigO A C D x y t₀ (T.implicit.nodes j) (-lam) hnlam).add
      (fdMixedSWCorner_convHeat2D_uxyy_isBigO A C D x y t₀ (T.implicit.nodes j) (-lam) lam hnlam
        hlam)).congr' ?_ EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    have hlt : lam * τ ≠ 0 := mul_ne_zero hlam hτ
    rw [fdBackward2_eq_fdForward2_neg, fdMixedSECorner_eq_fdMixedSWCorner_neg hlt hlt]
    simp only [convHeat2DPsiX_apply, neg_mul]; ring
  · refine (((fdMixedSWCorner_convHeat2D_uxxy_isBigO A C D x y t₀ (T.implicit.nodes j) (-lam) lam
      hnlam hlam).add
      (fdForward2_convHeat2D_uyyy_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam)).congr' ?_
      EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    have hlt : lam * τ ≠ 0 := mul_ne_zero hlam hτ
    rw [fdMixedSECorner_eq_fdMixedSWCorner_neg hlt hlt]
    simp only [convHeat2DPsiY_apply, neg_mul]; ring

/-- Section 5.3 / Appendix C verification on `convHeat2DSol A C`: the solution
satisfies `IsParabolicIBVP2D` and `IsFirstOrderPDESystem2D` on `(-1, 1)^2 × (0, 5]`, Stage 1
Option 1 and Option 2 agree up to $\mathcal{O}(\tau^3)$, all three south-boundary FD regimes
(south-interior, SW corner, SE corner) achieve $\mathcal{O}(\tau^3)$ stage accuracy, and the
Calvo–de Frutos–Novo boundary readout achieves $\mathcal{O}(\tau^4)$ accuracy. -/
theorem convHeat2DSol_section53_readout_isBigO (A C D x y t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let u := convHeat2DSol A C
    let ω : ℝ → ℝ := fun t ↦ u x y t
    let ux0 := curriedPartialX (fun a b ↦ u a b t₀) x y
    let uy0 := curriedPartialY (fun a b ↦ u a b t₀) x y
    let uxx0 := curriedPartialXX (fun a b ↦ u a b t₀) x y
    let uyx0 := curriedPartialX (fun a b ↦ curriedPartialY (fun p q ↦ u p q t₀) a b) x y
    let uxy0 := curriedPartialY (fun a b ↦ curriedPartialX (fun p q ↦ u p q t₀) a b) x y
    let uyy0 := curriedPartialYY (fun a b ↦ u a b t₀) x y
    let uxxx0 := iteratedDeriv 3 (fun x' ↦ u x' y t₀) x
    let uyyx0 := curriedPartialX (fun a b ↦ curriedPartialYY (fun p q ↦ u p q t₀) a b) x y
    let uxxy0 := curriedPartialY (fun a b ↦ curriedPartialXX (fun p q ↦ u p q t₀) a b) x y
    let uyyy0 := iteratedDeriv 3 (fun y' ↦ u x y' t₀) y
    IsParabolicIBVP2D (fun z ↦ -C * z) (fun z ↦ -C * z) (fun q₁ _ ↦ D * q₁) (fun _ q₂ ↦ D * q₂)
      (fun z _ _ _ ↦ (2 * D - 1) * z) (fun a b ↦ u a b 0) u (-1) 1 (-1) 1 5 u ∧
    IsFirstOrderPDESystem2D (fun z ↦ -C * z) (fun z ↦ -C * z) (fun q₁ _ ↦ D * q₁)
      (fun _ q₂ ↦ D * q₂) (fun z _ _ _ ↦ (2 * D - 1) * z) (fun a b ↦ u a b 0) u (-1) 1 (-1) 1 5
      u (fun a b t ↦ A * Real.exp (-t) * Real.cos (a + C * t) * Real.cos (b + C * t))
      (fun a b t ↦ -(A * Real.exp (-t) * Real.sin (a + C * t) * Real.sin (b + C * t))) ∧
    ((fun τ ↦ linearHeat2DStage1Opt1 dirk3Nu C D τ (ω t₀) ux0 uy0 uxx0 uyx0 uxy0 uyy0
        uxxx0 uyyx0 uxxy0 uyyy0 (deriv ω (t₀ + dirk3Nu * τ)) -
      linearHeat2DStage1Opt2 dirk3Nu C D τ (ω t₀) ux0 uy0 uxx0 uyx0 uxy0 uyy0
        uxxx0 uyyx0 uxxy0 uyyy0 (deriv ω t₀) (deriv ω (t₀ + dirk3Nu * τ)))
      =O[𝓝 0] (fun τ ↦ τ ^ 3)) ∧
    (∀ i : Fin 4, (fun τ : ℝ ↦ alg3StageU 2 calvo3Tableau ux0 uy0
        (fun r ↦ iteratedDeriv r ω t₀) (fun j ↦ deriv ω (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ D * fdCentered2 (lam * τ) (fun x' ↦ curriedPartialX
          (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x' y) x +
          D * fdMixedSouthInterior (lam * τ) (lam * τ) (fun a b ↦ curriedPartialY
            (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y)
        (fun j ↦ D * fdMixedSouthInterior (lam * τ) (lam * τ) (fun a b ↦ curriedPartialX
          (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y +
          D * fdForward2 (lam * τ) (fun y' ↦ curriedPartialY
            (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x y') y)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D calvo3Tableau ux0 uy0 ω (fun t ↦ -u x y t)
        (convHeat2DUyx A C x y) (convHeat2DUyx A C x y) (fun t ↦ -u x y t)
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    (∀ i : Fin 4, (fun τ : ℝ ↦ alg3StageU 2 calvo3Tableau ux0 uy0
        (fun r ↦ iteratedDeriv r ω t₀) (fun j ↦ deriv ω (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ D * fdForward2 (lam * τ) (fun x' ↦ curriedPartialX
          (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x' y) x +
          D * fdMixedSWCorner (lam * τ) (lam * τ) (fun a b ↦ curriedPartialY
            (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y)
        (fun j ↦ D * fdMixedSWCorner (lam * τ) (lam * τ) (fun a b ↦ curriedPartialX
          (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y +
          D * fdForward2 (lam * τ) (fun y' ↦ curriedPartialY
            (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x y') y)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D calvo3Tableau ux0 uy0 ω (fun t ↦ -u x y t)
        (convHeat2DUyx A C x y) (convHeat2DUyx A C x y) (fun t ↦ -u x y t)
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    (∀ i : Fin 4, (fun τ : ℝ ↦ alg3StageU 2 calvo3Tableau ux0 uy0
        (fun r ↦ iteratedDeriv r ω t₀) (fun j ↦ deriv ω (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ convHeat2DUyx A C x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ -u x y (t₀ + calvo3Tableau.explicit.nodes j * τ))
        (fun j ↦ D * fdBackward2 (lam * τ) (fun x' ↦ curriedPartialX
          (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x' y) x +
          D * fdMixedSECorner (lam * τ) (lam * τ) (fun a b ↦ curriedPartialY
            (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y)
        (fun j ↦ D * fdMixedSECorner (lam * τ) (lam * τ) (fun a b ↦ curriedPartialX
          (fun p q ↦ u p q (t₀ + calvo3Tableau.implicit.nodes j * τ)) a b) x y +
          D * fdForward2 (lam * τ) (fun y' ↦ curriedPartialY
            (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes j * τ)) x y') y)
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiX A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r (convHeat2DPsiY A C D x y)
          (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) τ i -
      exactIMEXStageU2D calvo3Tableau ux0 uy0 ω (fun t ↦ -u x y t)
        (convHeat2DUyx A C x y) (convHeat2DUyx A C x y) (fun t ↦ -u x y t)
        (convHeat2DPsiX A C D x y) (convHeat2DPsiY A C D x y)
        (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) (linearHeat2DXiOp C D) t₀ τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    ((fun τ ↦ ω t₀ + τ * ∑ i : Fin 4, calvo3Tableau.explicit.weights i *
          linearHeat2DXiOp C D i.1
            (curriedPartialX (fun a b ↦ u a b (t₀ + calvo3Tableau.explicit.nodes i * τ)) x y)
            (curriedPartialY (fun a b ↦ u a b (t₀ + calvo3Tableau.explicit.nodes i * τ)) x y)
            (ω (t₀ + calvo3Tableau.explicit.nodes i * τ)) +
        τ * ∑ i : Fin 4, calvo3Tableau.implicit.weights i * (D *
          curriedPartialXX (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes i * τ)) x y +
          D * curriedPartialYY (fun a b ↦ u a b (t₀ + calvo3Tableau.implicit.nodes i * τ)) x y) -
        ω (t₀ + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 4)) := by
  intro u ω ux0 uy0 uxx0 uyx0 uxy0 uyy0 uxxx0 uyyx0 uxxy0 uyyy0
  have hω : ContDiff ℝ 4 ω := by
    have h : ω = (fun q : ℝ × ℝ × ℝ ↦ convHeat2DSol A C q.1 q.2.1 q.2.2) ∘
        (fun t ↦ (x, y, t)) := rfl
    rw [h]
    exact ((contDiff_convHeat2DSol A C).of_le (by simp)).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  refine ⟨convHeat2DSol_isParabolicIBVP2D A C D, convHeat2DSol_isFirstOrderPDESystem2D A C D, ?_,
    fun i ↦ alg3_u_convHeat2DSol_fd_isBigO calvo3Tableau rfl A C D x y t₀ hlam i,
    fun i ↦ alg3_u_convHeat2DSol_swCorner_isBigO calvo3Tableau rfl A C D x y t₀ hlam i,
    fun i ↦ alg3_u_convHeat2DSol_seCorner_isBigO calvo3Tableau rfl A C D x y t₀ hlam i, ?_⟩
  · have hden_lim : Tendsto (fun τ : ℝ ↦ 1 + dirk3Nu * τ * (2 * D - 1)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun τ : ℝ ↦ 1 + dirk3Nu * τ * (2 * D - 1)) := by fun_prop
      simpa using hc.tendsto 0
    have hd1 : (fun τ : ℝ ↦ τ ^ 2 * (deriv ω (t₀ + dirk3Nu * τ) - deriv ω t₀)) =O[𝓝 0]
        (fun τ ↦ τ ^ 3) :=
      ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝 0)).mul
        (contDiff_one_sub_isBigO2D ((hω.of_le (by norm_num)).deriv' (n := 1)) t₀
          dirk3Nu)).congr_right fun τ ↦ by ring
    set R := C * (C * uxx0 + C * uyx0 + (2 * D - 1) * ux0 + D * uxxx0 + D * uyyx0) +
      C * (C * uxy0 + C * uyy0 + (2 * D - 1) * uy0 + D * uxxy0 + D * uyyy0)
    have hnum_O : (fun τ : ℝ ↦
        (dirk3Nu * τ * deriv ω (t₀ + dirk3Nu * τ) - dirk3Nu ^ 2 * τ ^ 2 * R) -
        (1 + dirk3Nu * τ * (2 * D - 1)) * (dirk3Nu * τ * deriv ω (t₀ + dirk3Nu * τ) -
          dirk3Nu ^ 2 * τ ^ 2 * (2 * D - 1) * deriv ω t₀ - dirk3Nu ^ 2 * τ ^ 2 * R))
        =O[𝓝 0] (fun τ ↦ τ ^ 3) :=
      ((hd1.const_mul_left (-(dirk3Nu ^ 2 * (2 * D - 1)))).add
        ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 3) (𝓝 0)).const_mul_left
          (dirk3Nu ^ 3 * (2 * D - 1) * ((2 * D - 1) * deriv ω t₀ + R)))).congr
        (fun τ ↦ by ring) (fun _ ↦ by ring)
    refine (isBigO_div_one2D hden_lim hnum_O).congr' ?_ EventuallyEq.rfl
    filter_upwards [hden_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
    have hne := den_ne_zero_of_ball2D hτ
    rw [linearHeat2DStage1Opt1_apply, linearHeat2DStage1Opt2_apply]
    dsimp only [R]; field_simp [hne]; ring
  · refine boundary_treatment_readout_isBigO calvo3Tableau_isIMEXOrderThree.2.1
      calvo3Tableau_explicit_weights_eq_implicit hω t₀ fun τ i ↦ Or.inr ?_
    have hpde :=
      (convHeat2DSol_solves_pde A C D x y (t₀ + calvo3Tableau.implicit.nodes i * τ)).deriv
    rw [curriedDiv2D_apply, curriedDiv2D_apply, curriedPartialX_const_mul,
      curriedPartialY_const_mul, curriedPartialX_const_mul, curriedPartialY_const_mul,
      curriedPartialX_curriedPartialX, curriedPartialY_curriedPartialY] at hpde
    have hnode : calvo3Tableau.explicit.nodes i = calvo3Tableau.implicit.nodes i :=
      congrFun calvo3Tableau_hasSharedNodes i
    dsimp only [ω, u]
    rw [hnode, hpde]
    simp only [linearHeat2DXiOp_apply]
    ring

/-- Benchmark parameters ($C = 0.1$, $D = 1$) for Section 5.3 / Table 3: the Appendix C Option 1
denominator `1 + dirk3Nu * τ * (2 * 1 - 1)` is strictly positive for all `τ ≥ 0`. -/
theorem convHeat2DSol_benchmark_den_pos {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < 1 + dirk3Nu * τ * (2 * 1 - 1 : ℝ) := by
  have h1 : 0 ≤ dirk3Nu * τ * (2 * 1 - 1 : ℝ) :=
    mul_nonneg (mul_nonneg dirk3Nu_pos.le hτ) (by norm_num)
  linarith

/-- Appendix C.4 south-west corner erratum (`main.tex` line 1282): on `convHeat2DSol 1 C` at
`(-1, -1, 0)` with $\Delta x = \Delta y = \lambda \tau$ ($\lambda \ne 0$), omitting the factor `4`
on $(\hat{u}_x)_{i+1,j+1}$ shifts the stencil by
`-3 * (Real.cos (-1 + lam * τ)) ^ 2 / (lam ^ 2 * τ ^ 2)`, yielding limit
`-3 * (Real.cos 1) ^ 2 / lam ^ 2 ≠ 0` after multiplying by `τ ^ 2` and hence failure to stay
bounded as $\tau \to 0$. -/
theorem convHeat2DSol_swCornerUnrepaired_erratum (C : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let u := convHeat2DSol 1 C
    let ux : ℝ → ℝ → ℝ := fun x' y' ↦ curriedPartialX (fun a b ↦ u a b 0) x' y'
    let rep : ℝ → ℝ := fun τ ↦ fdMixedSWCorner (lam * τ) (lam * τ) ux (-1) (-1)
    let unrep : ℝ → ℝ := fun τ ↦ fdMixedSWCornerUnrepaired (lam * τ) (lam * τ) ux (-1) (-1)
    (∀ τ ≠ 0, unrep τ - rep τ = -3 * (Real.cos (-1 + lam * τ)) ^ 2 / (lam ^ 2 * τ ^ 2)) ∧
    Tendsto (fun τ ↦ τ ^ 2 * (unrep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1))) (𝓝[≠] 0)
      (𝓝 (-3 * (Real.cos 1) ^ 2 / lam ^ 2)) ∧
    -3 * (Real.cos 1) ^ 2 / lam ^ 2 ≠ 0 ∧
    ¬ (fun τ ↦ unrep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1))
      =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
  intro u ux rep unrep
  have hux_eval : ∀ x' y' : ℝ, ux x' y' = Real.cos x' * Real.cos y' := fun x' y' ↦ by
    dsimp only [ux, u]
    rw [curriedPartialX_convHeat2DSol]
    simp
  have hdiff : ∀ τ ≠ 0, unrep τ - rep τ =
      -3 * (Real.cos (-1 + lam * τ)) ^ 2 / (lam ^ 2 * τ ^ 2) := fun τ hτ ↦ by
    dsimp only [unrep, rep]
    rw [fdMixedSWCornerUnrepaired_apply, fdMixedSWCorner_apply]
    simp_rw [hux_eval]
    field_simp [hlam, hτ]; ring
  have htend_diff : Tendsto (fun τ : ℝ ↦ τ ^ 2 * (unrep τ - rep τ)) (𝓝[≠] 0)
      (𝓝 (-3 * (Real.cos 1) ^ 2 / lam ^ 2)) := by
    have hc : Continuous fun τ : ℝ ↦ -3 * (Real.cos (-1 + lam * τ)) ^ 2 / lam ^ 2 := by fun_prop
    have hval0 : -3 * (Real.cos (-1 + lam * 0)) ^ 2 / lam ^ 2 = -3 * (Real.cos 1) ^ 2 / lam ^ 2 :=
      by simp [Real.cos_neg]
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by rw [hval0])
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    rw [hdiff τ hτ]
    field_simp [hlam, hτ]
  have huxCont : ContDiff ℝ 4 (Function.uncurry ux) := by
    have hfun : Function.uncurry ux = fun p : ℝ × ℝ ↦ Real.cos p.1 * Real.cos p.2 := by
      ext p; exact hux_eval p.1 p.2
    rw [hfun]; fun_prop
  have hrepO : (fun τ : ℝ ↦ τ ^ 2 * (rep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1)))
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 4) := by
    have hsq := Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)
    exact (hsq.mul (fdMixedSWCorner_sub_mixedDeriv_isBigO huxCont hlam hlam (-1) (-1))).congr
      (fun _ ↦ rfl) (fun τ ↦ by ring)
  have htend_rep0 : Tendsto
      (fun τ : ℝ ↦ τ ^ 2 * (rep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1))) (𝓝[≠] 0) (𝓝 0) :=
    hrepO.trans_tendsto
      (by simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have htend_unrep : Tendsto
      (fun τ ↦ τ ^ 2 * (unrep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1))) (𝓝[≠] 0)
      (𝓝 (-3 * (Real.cos 1) ^ 2 / lam ^ 2)) := by
    simpa only [add_zero] using (htend_diff.add htend_rep0).congr fun τ ↦ by ring
  have hne : -3 * (Real.cos 1) ^ 2 / lam ^ 2 ≠ 0 := by
    have hcos_ne : Real.cos 1 ≠ 0 := ne_of_gt Real.cos_one_pos
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos_ne)) (pow_ne_zero 2 hlam)
  refine ⟨hdiff, htend_unrep, hne, fun hO ↦ hne ?_⟩
  have hO2 : (fun τ : ℝ ↦ τ ^ 2 * (unrep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1)))
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) :=
    ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).mul hO).congr_right fun τ ↦ mul_one _
  have h0 : Tendsto (fun τ : ℝ ↦ τ ^ 2 * (unrep τ - deriv (fun x' ↦ deriv (ux x') (-1)) (-1)))
      (𝓝[≠] 0) (𝓝 0) :=
    hO2.trans_tendsto
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique htend_unrep h0

end Section53AndCorners

end Papers.arxiv_2410_02927
