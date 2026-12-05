module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03147.LayerMatrices2D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 2D $S_1$ Well-Posedness, Exterior Kernel Triviality, and $\sigma_a = 0$ Sharpness

Establishes unconditional unique solvability of the 2D Tailored Finite Point Method (TFPM) global
boundary/interface system (`Mesh2D.IsGlobalSolution`) and of the Case II exterior layer subsystem
(`LayerDecomp2D.IsExteriorSolution`) for the four-direction (`N = 1`) balanced 2D $S_N$ quadrature
rule (`snBalanced2D`) on arbitrary non-uniform Cartesian grids with strictly positive cell
absorption (`0 < σ_{a,i,j}`), together with an explicit nonzero homogeneous solution at `σ_a = 0`
proving sharpness of the absorption hypothesis for `arXiv:2401.03147v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03147.sq_sinh_sub_self_lt`, `two_var_sinh_cosh_ineq`,
  `two_var_exp_neg_ineq`: universal one- and two-variable hyperbolic and exponential determinant
  inequalities governing 2D midpoint flux coercivity across arbitrary aspect ratios and optical
  depths.
- `Papers.arxiv_2401_03147.cellMidFluxQuad`, `cellMidFluxQuad_snBalanced2D_one_neg`,
  `cellMidFluxQuad_snBalanced2D_one_nonpos`, `cellMidFluxQuad_snBalanced2D_one_eq_zero_iff`:
  single-cell net outward midpoint quadratic flux and its strict negative definiteness on
  `snBalanced2D_one_cellBasis C` whenever `0 < C.sigmaA`.
- `Papers.arxiv_2401_03147.Mesh2D.sum_cellMidFluxQuad_nonneg_of_inflow_zero`,
  `Mesh2D.IsAbsorbingSnOne`, `Mesh2D.mkSnOne`, `Mesh2D.mkSnOne_isAbsorbingSnOne`,
  `Mesh2D.uniformSnOne_isAbsorbingSnOne`, `Mesh2D.eq_zero_on_subset_of_absorbing_cells`,
  `Mesh2D.eq_zero_on_subset_of_isAbsorbingSnOne`: cell-subset outward flux conservation,
  non-uniform 2D $S_1$ mesh constructor, and subset kernel vanishing.
- `Papers.arxiv_2401_03147.Mesh2D.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne`,
  `Mesh2D.existsUnique_isGlobalSolution_of_isAbsorbingSnOne`,
  `LayerDecomp2D.isExteriorSolution_zero_eq_zero_of_absorbing_exterior`,
  `LayerDecomp2D.existsUnique_exteriorSolution_of_absorbing_exterior`,
  `LayerDecomp2D.isExteriorSolution_zero_eq_zero_of_isAbsorbingSnOne`,
  `LayerDecomp2D.existsUnique_exteriorSolution_of_isAbsorbingSnOne`: unconditional global 2D TFPM
  well-posedness and Case II exterior subsystem well-posedness.
- `Papers.arxiv_2401_03147.pureScatteringSnOneMesh`, `pureScatteringSnOneSpuriousCoeff`,
  `pureScatteringSnOne_spurious_globalSolution`, `not_trivial_kernel_pureScatteringSnOneMesh`,
  `nonuniformAbsorbing4x4_wellPosed`: explicit `σ_a = 0, N = 1` spurious midpoint kernel mode on
  `[0, 1] × [0, 1]` and non-uniform `4 × 4` absorbing multi-layer non-vacuity witness.

## Source correspondence

- Section 2.3 (`\label{eq:basefunction}`, `main.tex:471–537`): `cellMidFluxQuad`,
  `cellMidFluxQuad_snBalanced2D_one_neg`, `Mesh2D.mkSnOne`, `Mesh2D.IsAbsorbingSnOne`,
  `Mesh2D.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne`,
  `Mesh2D.existsUnique_isGlobalSolution_of_isAbsorbingSnOne`,
  `pureScatteringSnOne_spurious_globalSolution`.
- Section 4.1–4.2 (`\label{proposition1}`, `main.tex:1241–1355`):
  `LayerDecomp2D.isExteriorSolution_zero_eq_zero_of_absorbing_exterior`,
  `LayerDecomp2D.isExteriorSolution_zero_eq_zero_of_isAbsorbingSnOne`,
  `LayerDecomp2D.existsUnique_exteriorSolution_of_isAbsorbingSnOne`,
  `nonuniformAbsorbing4x4_wellPosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Finset

/-! ### 1. Universal Hyperbolic and Exponential Determinant Inequalities -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hgt : 1 < Real.exp x := by simpa using Real.exp_lt_exp.mpr hx
  have hsq : 0 < Real.exp (-x) * (Real.exp x - 1) ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (by linarith))
  have hid : Real.exp (-x) * (Real.exp x - 1) ^ 2 =
      (Real.exp x * Real.exp (-x)) * Real.exp x -
        2 * (Real.exp x * Real.exp (-x)) + Real.exp (-x) := by ring
  rw [hid, h1, one_mul, mul_one] at hsq
  linarith

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t - t
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f (Real.cosh t - 1) t := by
    intro t _
    exact (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hderiv t (by rwa [interior_Ici])).deriv]
      linarith [one_lt_cosh_of_pos ht]
  have h0 : f 0 < f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa [f] using h0

private lemma sinh_sub_self_lt_mul_cosh_sub_one {x : ℝ} (hx : 0 < x) :
    Real.sinh x - x < x * (Real.cosh x - 1) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    convert h1 using 2
    ring
  have hcont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht (sinh_pos_of_pos ht)
  have h0 : g 0 < g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

/-- Sharp one-variable hyperbolic inequality `(sinh x - x)^2 < x * sinh x * (cosh x - 1)` for all
`x > 0`. -/
theorem sq_sinh_sub_self_lt {x : ℝ} (hx : 0 < x) :
    (Real.sinh x - x) ^ 2 < x * Real.sinh x * (Real.cosh x - 1) := by
  have hpos : 0 < Real.sinh x - x := sub_pos.mpr (lt_sinh_of_pos hx)
  have h1 : Real.sinh x - x < Real.sinh x := by linarith
  have h2 : Real.sinh x - x < x * (Real.cosh x - 1) := sinh_sub_self_lt_mul_cosh_sub_one hx
  have hmul := mul_lt_mul'' h1 h2 hpos.le hpos.le
  nlinarith

/-- Universal two-variable hyperbolic inequality
`(y * sinh x + x * sinh y)^2 < 4 * x * y * sinh x * cosh x * sinh y * cosh y` for all `x > 0` and
`y > 0`. -/
theorem two_var_sinh_cosh_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y * Real.sinh x + x * Real.sinh y) ^ 2 <
      4 * x * y * Real.sinh x * Real.cosh x * Real.sinh y * Real.cosh y := by
  set sx := Real.sinh x / x
  set sy := Real.sinh y / y
  set cx := Real.cosh x
  set cy := Real.cosh y
  have hsx_mul : sx * x = Real.sinh x := div_mul_cancel₀ _ hx.ne'
  have hsy_mul : sy * y = Real.sinh y := div_mul_cancel₀ _ hy.ne'
  have hsx_gt : 1 < sx := (lt_div_iff₀ hx).mpr (by linarith [lt_sinh_of_pos hx])
  have hsy_gt : 1 < sy := (lt_div_iff₀ hy).mpr (by linarith [lt_sinh_of_pos hy])
  have hcx_gt : 1 < cx := one_lt_cosh_of_pos hx
  have hcy_gt : 1 < cy := one_lt_cosh_of_pos hy
  have hax_sq : (sx - 1) ^ 2 < sx * (cx - 1) := by
    have hraw := sq_sinh_sub_self_lt hx
    have hrew1 : (Real.sinh x - x) ^ 2 = x ^ 2 * (sx - 1) ^ 2 := by rw [← hsx_mul]; ring
    have hrew2 : x * Real.sinh x * (cx - 1) = x ^ 2 * (sx * (cx - 1)) := by rw [← hsx_mul]; ring
    rw [hrew1, hrew2] at hraw
    exact lt_of_mul_lt_mul_left hraw (sq_nonneg x)
  have hay_sq : (sy - 1) ^ 2 < sy * (cy - 1) := by
    have hraw := sq_sinh_sub_self_lt hy
    have hrew1 : (Real.sinh y - y) ^ 2 = y ^ 2 * (sy - 1) ^ 2 := by rw [← hsy_mul]; ring
    have hrew2 : y * Real.sinh y * (cy - 1) = y ^ 2 * (sy * (cy - 1)) := by rw [← hsy_mul]; ring
    rw [hrew1, hrew2] at hraw
    exact lt_of_mul_lt_mul_left hraw (sq_nonneg y)
  have hdiff_lt : (sx - sy) ^ 2 < sx * (cx - 1) + sy * (cy - 1) := by
    have hprod : 0 < (sx - 1) * (sy - 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hsum_lt : sx * (cx - 1) + sy * (cy - 1) < 4 * sx * sy * (cx * cy - 1) := by
    have hident : 4 * sx * sy * (cx * cy - 1) - (sx * (cx - 1) + sy * (cy - 1)) =
        sx * (cx - 1) * (4 * sy - 1) + sy * (cy - 1) * (4 * sx - 1) +
          4 * sx * sy * ((cx - 1) * (cy - 1)) := by ring
    have hp1 : 0 < sx * (cx - 1) * (4 * sy - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp2 : 0 < sy * (cy - 1) * (4 * sx - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp3 : 0 < 4 * sx * sy * ((cx - 1) * (cy - 1)) :=
      mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
    linarith
  have hplus_lt : (sx + sy) ^ 2 < 4 * sx * sy * cx * cy := by nlinarith
  have hxy_sq : 0 < (x * y) ^ 2 := sq_pos_of_pos (mul_pos hx hy)
  have hscaled := mul_lt_mul_of_pos_right hplus_lt hxy_sq
  have hlhs : (sx + sy) ^ 2 * (x * y) ^ 2 = (y * Real.sinh x + x * Real.sinh y) ^ 2 := by
    calc (sx + sy) ^ 2 * (x * y) ^ 2 = (y * (sx * x) + x * (sy * y)) ^ 2 := by ring
      _ = (y * Real.sinh x + x * Real.sinh y) ^ 2 := by rw [hsx_mul, hsy_mul]
  have hrhs : 4 * sx * sy * cx * cy * (x * y) ^ 2 =
      4 * x * y * Real.sinh x * cx * Real.sinh y * cy := by
    calc 4 * sx * sy * cx * cy * (x * y) ^ 2
        = 4 * x * y * (sx * x) * cx * (sy * y) * cy := by ring
      _ = 4 * x * y * Real.sinh x * cx * Real.sinh y * cy := by rw [hsx_mul, hsy_mul]
  linarith

/-- Exponential form of `two_var_sinh_cosh_ineq`: for all `x > 0` and `y > 0` with
`rx = exp(-x)` and `ry = exp(-y)`,
`(y * (1 - rx^2) * ry + x * rx * (1 - ry^2))^2 < x * y * (1 - rx^4) * (1 - ry^4)`. -/
theorem two_var_exp_neg_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let rx := Real.exp (-x)
    let ry := Real.exp (-y)
    (y * (1 - rx ^ 2) * ry + x * rx * (1 - ry ^ 2)) ^ 2 <
      x * y * (1 - rx ^ 4) * (1 - ry ^ 4) := by
  intro rx ry
  have hrx_exp : rx * Real.exp x = 1 := by
    dsimp only [rx]; rw [← Real.exp_add]; simp
  have hry_exp : ry * Real.exp y = 1 := by
    dsimp only [ry]; rw [← Real.exp_add]; simp
  have hrx_sq : 1 - rx ^ 2 = 2 * rx * Real.sinh x := by
    rw [Real.sinh_eq]; dsimp only [rx]; linear_combination -hrx_exp
  have hry_sq : 1 - ry ^ 2 = 2 * ry * Real.sinh y := by
    rw [Real.sinh_eq]; dsimp only [ry]; linear_combination -hry_exp
  have hrx_add : 1 + rx ^ 2 = 2 * rx * Real.cosh x := by
    rw [Real.cosh_eq]; dsimp only [rx]; linear_combination -hrx_exp
  have hry_add : 1 + ry ^ 2 = 2 * ry * Real.cosh y := by
    rw [Real.cosh_eq]; dsimp only [ry]; linear_combination -hry_exp
  have hrx_four : 1 - rx ^ 4 = 4 * rx ^ 2 * Real.sinh x * Real.cosh x := by
    calc 1 - rx ^ 4 = (1 - rx ^ 2) * (1 + rx ^ 2) := by ring
      _ = (2 * rx * Real.sinh x) * (2 * rx * Real.cosh x) := by rw [hrx_sq, hrx_add]
      _ = 4 * rx ^ 2 * Real.sinh x * Real.cosh x := by ring
  have hry_four : 1 - ry ^ 4 = 4 * ry ^ 2 * Real.sinh y * Real.cosh y := by
    calc 1 - ry ^ 4 = (1 - ry ^ 2) * (1 + ry ^ 2) := by ring
      _ = (2 * ry * Real.sinh y) * (2 * ry * Real.cosh y) := by rw [hry_sq, hry_add]
      _ = 4 * ry ^ 2 * Real.sinh y * Real.cosh y := by ring
  have hpos : 0 < 4 * rx ^ 2 * ry ^ 2 := by
    have hrx_pos : 0 < rx := Real.exp_pos _
    have hry_pos : 0 < ry := Real.exp_pos _
    positivity
  have hmain := mul_lt_mul_of_pos_left (two_var_sinh_cosh_ineq hx hy) hpos
  calc (y * (1 - rx ^ 2) * ry + x * rx * (1 - ry ^ 2)) ^ 2
      = 4 * rx ^ 2 * ry ^ 2 * (y * Real.sinh x + x * Real.sinh y) ^ 2 := by
        rw [hrx_sq, hry_sq]; ring
    _ < 4 * rx ^ 2 * ry ^ 2 *
          (4 * x * y * Real.sinh x * Real.cosh x * Real.sinh y * Real.cosh y) := hmain
    _ = x * y * (1 - rx ^ 4) * (1 - ry ^ 4) := by rw [hrx_four, hry_four]; ring

/-! ### 2. Strict Negative Definiteness of Single-Cell $S_1$ Midpoint Flux -/

/-- Net outward quadratic midpoint flux across the four edges of cell `C` for a four-direction
(`N = 1`) cell basis `B` and coefficient vector `α : Fin 8 → ℝ`. -/
noncomputable def cellMidFluxQuad (C : Cell2D)
    (B : CellBasis2D 4 C (snBalanced2D (N := 1) le_rfl).toQuad2D) (α : Fin 8 → ℝ) : ℝ :=
  (C.yT - C.yB) * ∑ m : Fin 4,
      (snBalanced2D (N := 1) le_rfl).omega m * (snBalanced2D (N := 1) le_rfl).c m *
        ((B.eval α C.xR C.midY m) ^ 2 - (B.eval α C.xL C.midY m) ^ 2) +
    (C.xR - C.xL) * ∑ m : Fin 4,
      (snBalanced2D (N := 1) le_rfl).omega m * (snBalanced2D (N := 1) le_rfl).s m *
        ((B.eval α C.midX C.yT m) ^ 2 - (B.eval α C.midX C.yB m) ^ 2)

/-- Unfolding formula for `cellMidFluxQuad`. -/
theorem cellMidFluxQuad_def (C : Cell2D)
    (B : CellBasis2D 4 C (snBalanced2D (N := 1) le_rfl).toQuad2D) (α : Fin 8 → ℝ) :
    cellMidFluxQuad C B α =
      (C.yT - C.yB) * ∑ m : Fin 4,
          (snBalanced2D (N := 1) le_rfl).omega m * (snBalanced2D (N := 1) le_rfl).c m *
            ((B.eval α C.xR C.midY m) ^ 2 - (B.eval α C.xL C.midY m) ^ 2) +
        (C.xR - C.xL) * ∑ m : Fin 4,
          (snBalanced2D (N := 1) le_rfl).omega m * (snBalanced2D (N := 1) le_rfl).s m *
            ((B.eval α C.midX C.yT m) ^ 2 - (B.eval α C.midX C.yB m) ^ 2) := rfl

@[simp]
theorem cellMidFluxQuad_zero (C : Cell2D)
    (B : CellBasis2D 4 C (snBalanced2D (N := 1) le_rfl).toQuad2D) :
    cellMidFluxQuad C B 0 = 0 := by
  simp [cellMidFluxQuad_def, CellBasis2D.eval_def]

private lemma binQuad_nonneg {d₁ c₁₂ d₂ : ℝ} (hd₁ : 0 < d₁) (hdet : c₁₂ ^ 2 < d₁ * d₂)
    (u v : ℝ) : 0 ≤ d₁ * u ^ 2 + 2 * c₁₂ * u * v + d₂ * v ^ 2 := by
  have hsq : d₁ * (d₁ * u ^ 2 + 2 * c₁₂ * u * v + d₂ * v ^ 2) =
      (d₁ * u + c₁₂ * v) ^ 2 + (d₁ * d₂ - c₁₂ ^ 2) * v ^ 2 := by ring
  have hnn : 0 ≤ (d₁ * u + c₁₂ * v) ^ 2 + (d₁ * d₂ - c₁₂ ^ 2) * v ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  nlinarith

private lemma binQuad_pos {d₁ c₁₂ d₂ u v : ℝ} (hd₁ : 0 < d₁) (hdet : c₁₂ ^ 2 < d₁ * d₂)
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < d₁ * u ^ 2 + 2 * c₁₂ * u * v + d₂ * v ^ 2 := by
  by_contra hle
  push Not at hle
  have hsq : d₁ * (d₁ * u ^ 2 + 2 * c₁₂ * u * v + d₂ * v ^ 2) =
      (d₁ * u + c₁₂ * v) ^ 2 + (d₁ * d₂ - c₁₂ ^ 2) * v ^ 2 := by ring
  have hv2 : v ^ 2 ≤ 0 := by nlinarith [sq_nonneg (d₁ * u + c₁₂ * v)]
  have hv0 : v = 0 := sq_eq_zero_iff.mp (le_antisymm hv2 (sq_nonneg v))
  subst hv0
  have hu2 : u ^ 2 ≤ 0 := by nlinarith
  have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm hu2 (sq_nonneg u))
  exact huv.elim (fun h ↦ h hu0) (fun h ↦ h rfl)

private lemma snBalanced2D_one_eval_quad :
    let Q := snBalanced2D (N := 1) le_rfl
    (∀ m : Fin 4, Q.omega m = 1 / 4) ∧
    Q.c = ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3] ∧
    Q.s = ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)] := by
  intro Q
  have hcast : ∀ m : Fin 4, m.cast (mul_assoc 2 1 (1 + 1)).symm = m := fun m ↦ Fin.ext rfl
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · simp only [Q, snBalanced2D_toQuad2D, Quad2D.cast_omega, sn2D_one_omega]
  · ext m
    simp only [Q, snBalanced2D_toQuad2D, Quad2D.cast_c, hcast, sn2D_one_c]
  · ext m
    simp only [Q, snBalanced2D_toQuad2D, Quad2D.cast_s, hcast, sn2D_one_s]

private lemma vec4_0 {α : Type*} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 0 = a0 := rfl
private lemma vec4_1 {α : Type*} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 1 = a1 := rfl
private lemma vec4_2 {α : Type*} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 2 = a2 := rfl
private lemma vec4_3 {α : Type*} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 3 = a3 := rfl

private lemma vec8_0 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 0 = a := rfl
private lemma vec8_1 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 1 = b := rfl
private lemma vec8_2 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 2 = c := rfl
private lemma vec8_3 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 3 = d := rfl
private lemma vec8_4 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 4 = e := rfl
private lemma vec8_5 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 5 = f := rfl
private lemma vec8_6 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 6 = g := rfl
private lemma vec8_7 {α : Type*} (a b c d e f g h : α) : ![a, b, c, d, e, f, g, h] 7 = h := rfl

private lemma expX_mid_evals (C : Cell2D) (Q : Quad2D 4) {μ r : ℝ} (hμ : 0 < μ)
    (hr : r = Real.exp (-(μ * (C.xR - C.xL) / (2 * C.eps)))) (ξ : Fin 4 → ℝ)
    (y : ℝ) (m : Fin 4) :
    (Mode2D.expX (-μ) ξ).eval C Q C.xR y m = r ^ 2 * ξ m ∧
    (Mode2D.expX (-μ) ξ).eval C Q C.xL y m = ξ m ∧
    (Mode2D.expX (-μ) ξ).eval C Q C.midX y m = r * ξ m ∧
    (Mode2D.expX μ ξ).eval C Q C.xR y m = ξ m ∧
    (Mode2D.expX μ ξ).eval C Q C.xL y m = r ^ 2 * ξ m ∧
    (Mode2D.expX μ ξ).eval C Q C.midX y m = r * ξ m := by
  have hr2 : Real.exp (2 * -(μ * (C.xR - C.xL) / (2 * C.eps))) = r ^ 2 := by
    rw [hr, ← Real.exp_nat_mul]; norm_num
  have heps : C.eps ≠ 0 := C.eps_pos.ne'
  have hif1 : (if -μ < 0 then C.xL else C.xR) = C.xL := by
    split_ifs with h
    · rfl
    · linarith
  have hif2 : (if μ < 0 then C.xL else C.xR) = C.xR := by
    split_ifs with h
    · linarith
    · rfl
  simp only [Mode2D.eval_expX, hif1, hif2, C.midX_def, sub_self, mul_zero, zero_div,
    Real.exp_zero, one_mul, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hr2]; congr 2; field_simp [heps]
  · rw [hr]; congr 2; field_simp [heps]; ring
  · rw [← hr2]; congr 2; field_simp [heps]; ring
  · rw [hr]; congr 2; field_simp [heps]; ring

private lemma expY_mid_evals (C : Cell2D) (Q : Quad2D 4) {μ r : ℝ} (hμ : 0 < μ)
    (hr : r = Real.exp (-(μ * (C.yT - C.yB) / (2 * C.eps)))) (η : Fin 4 → ℝ)
    (x : ℝ) (m : Fin 4) :
    (Mode2D.expY (-μ) η).eval C Q x C.yT m = r ^ 2 * η m ∧
    (Mode2D.expY (-μ) η).eval C Q x C.yB m = η m ∧
    (Mode2D.expY (-μ) η).eval C Q x C.midY m = r * η m ∧
    (Mode2D.expY μ η).eval C Q x C.yT m = η m ∧
    (Mode2D.expY μ η).eval C Q x C.yB m = r ^ 2 * η m ∧
    (Mode2D.expY μ η).eval C Q x C.midY m = r * η m := by
  have hr2 : Real.exp (2 * -(μ * (C.yT - C.yB) / (2 * C.eps))) = r ^ 2 := by
    rw [hr, ← Real.exp_nat_mul]; norm_num
  have heps : C.eps ≠ 0 := C.eps_pos.ne'
  have hif1 : (if -μ < 0 then C.yB else C.yT) = C.yB := by
    split_ifs with h
    · rfl
    · linarith
  have hif2 : (if μ < 0 then C.yB else C.yT) = C.yT := by
    split_ifs with h
    · linarith
    · rfl
  simp only [Mode2D.eval_expY, hif1, hif2, C.midY_def, sub_self, mul_zero, zero_div,
    Real.exp_zero, one_mul, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hr2]; congr 2; field_simp [heps]
  · rw [hr]; congr 2; field_simp [heps]; ring
  · rw [← hr2]; congr 2; field_simp [heps]; ring
  · rw [hr]; congr 2; field_simp [heps]; ring

private lemma snBalanced2D_one_modes_of_pos {C : Cell2D} (hsa : 0 < C.sigmaA) :
    (snBalanced2D_one_cellBasis C).modes =
      let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
      let b := lam / Real.sqrt 3
      ![Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1],
        Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0],
        Mode2D.expX (-lam) ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b],
        Mode2D.expX lam ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b],
        Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0],
        Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1],
        Mode2D.expY (-lam) ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b],
        Mode2D.expY lam ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]] := by
  change @ite _ (C.sigmaA = 0) (Classical.propDecidable _) _ _ = _
  split_ifs with h
  · exact absurd h hsa.ne'
  · rfl

private lemma snBalanced2D_one_modes_of_zero {C : Cell2D} (hsa : C.sigmaA = 0) :
    (snBalanced2D_one_cellBasis C).modes =
      ![Mode2D.expX (-Real.sqrt 3 * C.sigmaT) ![1, 0, 0, -1],
        Mode2D.expX (Real.sqrt 3 * C.sigmaT) ![0, 1, -1, 0],
        Mode2D.expY (-Real.sqrt 3 * C.sigmaT) ![1, -1, 0, 0],
        Mode2D.expY (Real.sqrt 3 * C.sigmaT) ![0, 0, 1, -1],
        Mode2D.poly1, Mode2D.polyX, Mode2D.polyY, Mode2D.polyXY] := by
  change @ite _ (C.sigmaA = 0) (Classical.propDecidable _) _ _ = _
  split_ifs
  rfl

private lemma scaled_exp_quad_det {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    let rx := Real.exp (-(κ * a))
    let ry := Real.exp (-(κ * b))
    (b * (1 - rx ^ 2) * ry + a * rx * (1 - ry ^ 2)) ^ 2 <
      a * b * (1 - rx ^ 4) * (1 - ry ^ 4) := by
  intro rx ry
  have hraw := two_var_exp_neg_ineq (mul_pos hκ ha) (mul_pos hκ hb)
  dsimp only at hraw
  have hlhs : ((κ * b) * (1 - rx ^ 2) * ry + (κ * a) * rx * (1 - ry ^ 2)) ^ 2 =
      κ ^ 2 * (b * (1 - rx ^ 2) * ry + a * rx * (1 - ry ^ 2)) ^ 2 := by ring
  have hrhs : (κ * a) * (κ * b) * (1 - rx ^ 4) * (1 - ry ^ 4) =
      κ ^ 2 * (a * b * (1 - rx ^ 4) * (1 - ry ^ 4)) := by ring
  rw [hlhs, hrhs] at hraw
  exact lt_of_mul_lt_mul_left hraw (sq_nonneg κ)

private lemma one_sub_exp_neg_pow_four_pos {u : ℝ} (hu : 0 < u) :
    0 < 1 - Real.exp (-u) ^ 4 := by
  have hlt : Real.exp (-u) ^ 4 < 1 := by
    rw [← Real.exp_nat_mul]
    push_cast
    exact Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma sum4_pos_of_binQuad {d₁ c₁₂ d₂ e₁ g₁₂ e₂ c₃₄ g₃₄ u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℝ}
    (hd₁ : 0 < d₁) (he₁ : 0 < e₁)
    (hdet1 : c₁₂ ^ 2 < d₁ * d₂) (hdet2 : g₁₂ ^ 2 < e₁ * e₂)
    (hdet3 : c₃₄ ^ 2 < d₁ * e₂) (hdet4 : g₃₄ ^ 2 < e₁ * d₂)
    (hnz : ¬ (u₁ = 0 ∧ v₁ = 0 ∧ u₂ = 0 ∧ v₂ = 0 ∧ u₃ = 0 ∧ v₃ = 0 ∧ u₄ = 0 ∧ v₄ = 0)) :
    0 < (d₁ * u₁ ^ 2 + 2 * c₁₂ * u₁ * v₁ + d₂ * v₁ ^ 2) +
      (e₁ * u₂ ^ 2 + 2 * g₁₂ * u₂ * v₂ + e₂ * v₂ ^ 2) +
      (d₁ * u₃ ^ 2 + 2 * c₃₄ * u₃ * v₃ + e₂ * v₃ ^ 2) +
      (e₁ * u₄ ^ 2 + 2 * g₃₄ * u₄ * v₄ + d₂ * v₄ ^ 2) := by
  have hq1 := binQuad_nonneg hd₁ hdet1 u₁ v₁
  have hq2 := binQuad_nonneg he₁ hdet2 u₂ v₂
  have hq3 := binQuad_nonneg hd₁ hdet3 u₃ v₃
  have hq4 := binQuad_nonneg he₁ hdet4 u₄ v₄
  by_cases hb1 : u₁ ≠ 0 ∨ v₁ ≠ 0
  · linarith [binQuad_pos hd₁ hdet1 hb1]
  · by_cases hb2 : u₂ ≠ 0 ∨ v₂ ≠ 0
    · linarith [binQuad_pos he₁ hdet2 hb2]
    · by_cases hb3 : u₃ ≠ 0 ∨ v₃ ≠ 0
      · linarith [binQuad_pos hd₁ hdet3 hb3]
      · have hb4 : u₄ ≠ 0 ∨ v₄ ≠ 0 := by
          push Not at hb1 hb2 hb3
          by_contra hb4
          push Not at hb4
          exact hnz ⟨hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2⟩
        linarith [binQuad_pos he₁ hdet4 hb4]

private lemma alpha8_not_all_pm_zero {α : Fin 8 → ℝ} (hα : α ≠ 0) :
    ¬ (α 0 - α 1 = 0 ∧ α 4 + α 5 = 0 ∧ α 2 + α 3 = 0 ∧ α 6 + α 7 = 0 ∧
      α 0 + α 1 = 0 ∧ α 6 - α 7 = 0 ∧ α 2 - α 3 = 0 ∧ α 4 - α 5 = 0) := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  apply hα; ext ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · change α 0 = 0; linarith
  · change α 1 = 0; linarith
  · change α 2 = 0; linarith
  · change α 3 = 0; linarith
  · change α 4 = 0; linarith
  · change α 5 = 0; linarith
  · change α 6 = 0; linarith
  · change α 7 = 0; linarith
  · omega

private lemma cellMidFluxQuad_snBalanced2D_one_eq_blocks {C : Cell2D} (hsa : 0 < C.sigmaA)
    (α : Fin 8 → ℝ) {dx dy lam b rxf ryf rxs rys : ℝ}
    (hdx_def : dx = C.xR - C.xL) (hdy_def : dy = C.yT - C.yB)
    (hlam_def : lam = C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))
    (hb_def : b = lam / Real.sqrt 3)
    (hrxf_def : rxf = Real.exp (-(Real.sqrt 3 * C.sigmaT * dx / (2 * C.eps))))
    (hryf_def : ryf = Real.exp (-(Real.sqrt 3 * C.sigmaT * dy / (2 * C.eps))))
    (hrxs_def : rxs = Real.exp (-(lam * dx / (2 * C.eps))))
    (hrys_def : rys = Real.exp (-(lam * dy / (2 * C.eps)))) :
    (-Real.sqrt 3 / 4) * cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α =
      ((dy / 16 * (1 - rxf ^ 4)) * (α 0 - α 1) ^ 2 +
        2 * ((dy * (1 - rxf ^ 2) * ryf + dx * rxf * (1 - ryf ^ 2)) / 16) *
          (α 0 - α 1) * (α 4 + α 5) +
        (dx / 16 * (1 - ryf ^ 4)) * (α 4 + α 5) ^ 2) +
      ((C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) * (α 2 + α 3) ^ 2 +
        2 * (C.sigmaT * b / 4 * (dy * (1 - rxs ^ 2) * rys + dx * rxs * (1 - rys ^ 2))) *
          (α 2 + α 3) * (α 6 + α 7) +
        (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) * (α 6 + α 7) ^ 2) +
      ((dy / 16 * (1 - rxf ^ 4)) * (α 0 + α 1) ^ 2 +
        2 * ((b * dy * (1 - rxf ^ 2) * rys + C.sigmaT * dx * rxf * (1 - rys ^ 2)) / 8) *
          (α 0 + α 1) * (α 6 - α 7) +
        (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) * (α 6 - α 7) ^ 2) +
      ((C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) * (α 2 - α 3) ^ 2 +
        2 * ((C.sigmaT * dy * (1 - rxs ^ 2) * ryf + b * dx * rxs * (1 - ryf ^ 2)) / 8) *
          (α 2 - α 3) * (α 4 - α 5) +
        (dx / 16 * (1 - ryf ^ 4)) * (α 4 - α 5) ^ 2) := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hlamf_pos : 0 < Real.sqrt 3 * C.sigmaT := mul_pos hs3_pos C.sigmaT_pos
  have hlam_pos : 0 < lam := by
    rw [hlam_def]
    exact mul_pos C.eps_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) C.sigmaT_pos) hsa))
  have hneg_lamf : -Real.sqrt 3 * C.sigmaT = -(Real.sqrt 3 * C.sigmaT) := by ring
  obtain ⟨hω, hc, hs⟩ := snBalanced2D_one_eval_quad
  let Q0 := (snBalanced2D (N := 1) le_rfl).toQuad2D
  let ξf1 : Fin 4 → ℝ := ![1, 0, 0, -1]
  let ξf2 : Fin 4 → ℝ := ![0, 1, -1, 0]
  let ξs1 : Fin 4 → ℝ := ![C.sigmaT + b, C.sigmaT - b, C.sigmaT - b, C.sigmaT + b]
  let ξs2 : Fin 4 → ℝ := ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b]
  let ηf1 : Fin 4 → ℝ := ![1, -1, 0, 0]
  let ηf2 : Fin 4 → ℝ := ![0, 0, 1, -1]
  let ηs1 : Fin 4 → ℝ := ![C.sigmaT + b, C.sigmaT + b, C.sigmaT - b, C.sigmaT - b]
  let ηs2 : Fin 4 → ℝ := ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b]
  have heval_pt : ∀ (x y : ℝ) (m : Fin 4),
      (snBalanced2D_one_cellBasis C).eval α x y m =
        α 0 * (Mode2D.expX (-(Real.sqrt 3 * C.sigmaT)) ξf1).eval C Q0 x y m +
        α 1 * (Mode2D.expX (Real.sqrt 3 * C.sigmaT) ξf2).eval C Q0 x y m +
        α 2 * (Mode2D.expX (-lam) ξs1).eval C Q0 x y m +
        α 3 * (Mode2D.expX lam ξs2).eval C Q0 x y m +
        α 4 * (Mode2D.expY (-(Real.sqrt 3 * C.sigmaT)) ηf1).eval C Q0 x y m +
        α 5 * (Mode2D.expY (Real.sqrt 3 * C.sigmaT) ηf2).eval C Q0 x y m +
        α 6 * (Mode2D.expY (-lam) ηs1).eval C Q0 x y m +
        α 7 * (Mode2D.expY lam ηs2).eval C Q0 x y m := by
    intro x y m
    rw [CellBasis2D.eval_apply, Fin.sum_univ_eight, snBalanced2D_one_modes_of_pos hsa]
    simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, hneg_lamf,
      ← hlam_def, ← hb_def, ξf1, ξf2, ξs1, ξs2, ηf1, ηf2, ηs1, ηs2]
    ring
  have hrxf' : rxf = Real.exp (-(Real.sqrt 3 * C.sigmaT * (C.xR - C.xL) / (2 * C.eps))) := by
    rwa [← hdx_def]
  have hryf' : ryf = Real.exp (-(Real.sqrt 3 * C.sigmaT * (C.yT - C.yB) / (2 * C.eps))) := by
    rwa [← hdy_def]
  have hrxs' : rxs = Real.exp (-(lam * (C.xR - C.xL) / (2 * C.eps))) := by rwa [← hdx_def]
  have hrys' : rys = Real.exp (-(lam * (C.yT - C.yB) / (2 * C.eps))) := by rwa [← hdy_def]
  have hxf := fun y m ↦ expX_mid_evals C Q0 hlamf_pos hrxf' ξf1 y m
  have hxf' := fun y m ↦ expX_mid_evals C Q0 hlamf_pos hrxf' ξf2 y m
  have hxs := fun y m ↦ expX_mid_evals C Q0 hlam_pos hrxs' ξs1 y m
  have hxs' := fun y m ↦ expX_mid_evals C Q0 hlam_pos hrxs' ξs2 y m
  have hyf := fun x m ↦ expY_mid_evals C Q0 hlamf_pos hryf' ηf1 x m
  have hyf' := fun x m ↦ expY_mid_evals C Q0 hlamf_pos hryf' ηf2 x m
  have hys := fun x m ↦ expY_mid_evals C Q0 hlam_pos hrys' ηs1 x m
  have hys' := fun x m ↦ expY_mid_evals C Q0 hlam_pos hrys' ηs2 x m
  have hvR : ∀ m : Fin 4, (snBalanced2D_one_cellBasis C).eval α C.xR C.midY m =
      α 0 * (rxf ^ 2 * ξf1 m) + α 1 * ξf2 m + α 2 * (rxs ^ 2 * ξs1 m) + α 3 * ξs2 m +
      α 4 * (ryf * ηf1 m) + α 5 * (ryf * ηf2 m) + α 6 * (rys * ηs1 m) + α 7 * (rys * ηs2 m) := by
    intro m
    rw [heval_pt, (hxf C.midY m).1, (hxf' C.midY m).2.2.2.1, (hxs C.midY m).1,
      (hxs' C.midY m).2.2.2.1, (hyf C.xR m).2.2.1, (hyf' C.xR m).2.2.2.2.2,
      (hys C.xR m).2.2.1, (hys' C.xR m).2.2.2.2.2]
  have hvL : ∀ m : Fin 4, (snBalanced2D_one_cellBasis C).eval α C.xL C.midY m =
      α 0 * ξf1 m + α 1 * (rxf ^ 2 * ξf2 m) + α 2 * ξs1 m + α 3 * (rxs ^ 2 * ξs2 m) +
      α 4 * (ryf * ηf1 m) + α 5 * (ryf * ηf2 m) + α 6 * (rys * ηs1 m) + α 7 * (rys * ηs2 m) := by
    intro m
    rw [heval_pt, (hxf C.midY m).2.1, (hxf' C.midY m).2.2.2.2.1, (hxs C.midY m).2.1,
      (hxs' C.midY m).2.2.2.2.1, (hyf C.xL m).2.2.1, (hyf' C.xL m).2.2.2.2.2,
      (hys C.xL m).2.2.1, (hys' C.xL m).2.2.2.2.2]
  have hvT : ∀ m : Fin 4, (snBalanced2D_one_cellBasis C).eval α C.midX C.yT m =
      α 0 * (rxf * ξf1 m) + α 1 * (rxf * ξf2 m) + α 2 * (rxs * ξs1 m) + α 3 * (rxs * ξs2 m) +
      α 4 * (ryf ^ 2 * ηf1 m) + α 5 * ηf2 m + α 6 * (rys ^ 2 * ηs1 m) + α 7 * ηs2 m := by
    intro m
    rw [heval_pt, (hxf C.yT m).2.2.1, (hxf' C.yT m).2.2.2.2.2, (hxs C.yT m).2.2.1,
      (hxs' C.yT m).2.2.2.2.2, (hyf C.midX m).1, (hyf' C.midX m).2.2.2.1,
      (hys C.midX m).1, (hys' C.midX m).2.2.2.1]
  have hvB : ∀ m : Fin 4, (snBalanced2D_one_cellBasis C).eval α C.midX C.yB m =
      α 0 * (rxf * ξf1 m) + α 1 * (rxf * ξf2 m) + α 2 * (rxs * ξs1 m) + α 3 * (rxs * ξs2 m) +
      α 4 * ηf1 m + α 5 * (ryf ^ 2 * ηf2 m) + α 6 * ηs1 m + α 7 * (rys ^ 2 * ηs2 m) := by
    intro m
    rw [heval_pt, (hxf C.yB m).2.2.1, (hxf' C.yB m).2.2.2.2.2, (hxs C.yB m).2.2.1,
      (hxs' C.yB m).2.2.2.2.2, (hyf C.midX m).2.1, (hyf' C.midX m).2.2.2.2.1,
      (hys C.midX m).2.1, (hys' C.midX m).2.2.2.2.1]
  rw [cellMidFluxQuad_def, ← hdx_def, ← hdy_def, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hω, hc, hs, hvR, hvL, hvT, hvB, ξf1, ξf2, ξs1, ξs2, ηf1, ηf2, ηs1, ηs2,
    vec4_0, vec4_1, vec4_2, vec4_3]
  field_simp [hs3]
  ring

/-- Strict negative definiteness of the single-cell midpoint flux on `snBalanced2D_one_cellBasis C`
when `0 < C.sigmaA`: every nonzero mode vector `α ≠ 0` has strictly negative net outward midpoint
flux `cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α < 0`. -/
theorem cellMidFluxQuad_snBalanced2D_one_neg {C : Cell2D} (hsa : 0 < C.sigmaA)
    {α : Fin 8 → ℝ} (hα : α ≠ 0) :
    cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α < 0 := by
  set dx := C.xR - C.xL with hdx_def
  set dy := C.yT - C.yB with hdy_def
  set lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA) with hlam_def
  set b := lam / Real.sqrt 3 with hb_def
  set rxf := Real.exp (-(Real.sqrt 3 * C.sigmaT * dx / (2 * C.eps))) with hrxf_def
  set ryf := Real.exp (-(Real.sqrt 3 * C.sigmaT * dy / (2 * C.eps))) with hryf_def
  set rxs := Real.exp (-(lam * dx / (2 * C.eps))) with hrxs_def
  set rys := Real.exp (-(lam * dy / (2 * C.eps))) with hrys_def
  have hflux_eq := cellMidFluxQuad_snBalanced2D_one_eq_blocks hsa α hdx_def hdy_def hlam_def
    hb_def hrxf_def hryf_def hrxs_def hrys_def
  have hdx : 0 < dx := sub_pos.mpr C.xL_lt_xR
  have hdy : 0 < dy := sub_pos.mpr C.yB_lt_yT
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hlamf_pos : 0 < Real.sqrt 3 * C.sigmaT := mul_pos hs3_pos C.sigmaT_pos
  have hlam_pos : 0 < lam := mul_pos C.eps_pos
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) C.sigmaT_pos) hsa))
  have hb_pos : 0 < b := div_pos hlam_pos hs3_pos
  have hbm : lam = Real.sqrt 3 * b := by rw [hb_def]; field_simp [hs3]
  have huf : 0 < Real.sqrt 3 * C.sigmaT * dx / (2 * C.eps) :=
    div_pos (mul_pos hlamf_pos hdx) (mul_pos (by norm_num) C.eps_pos)
  have hus : 0 < lam * dx / (2 * C.eps) :=
    div_pos (mul_pos hlam_pos hdx) (mul_pos (by norm_num) C.eps_pos)
  have hd1 : 0 < dy / 16 * (1 - rxf ^ 4) := by
    rw [hrxf_def]; exact mul_pos (div_pos hdy (by norm_num)) (one_sub_exp_neg_pow_four_pos huf)
  have he1 : 0 < C.sigmaT * b / 4 * dy * (1 - rxs ^ 4) := by
    rw [hrxs_def]
    exact mul_pos (mul_pos (div_pos (mul_pos C.sigmaT_pos hb_pos) (by norm_num)) hdy)
      (one_sub_exp_neg_pow_four_pos hus)
  have hκf : 0 < Real.sqrt 3 * C.sigmaT / (2 * C.eps) :=
    div_pos hlamf_pos (mul_pos (by norm_num) C.eps_pos)
  have hκs : 0 < lam / (2 * C.eps) := div_pos hlam_pos (mul_pos (by norm_num) C.eps_pos)
  have hκm : 0 < Real.sqrt 3 / (2 * C.eps) := div_pos hs3_pos (mul_pos (by norm_num) C.eps_pos)
  have hi1 := scaled_exp_quad_det hκf hdx hdy
  have hi2 := scaled_exp_quad_det hκs hdx hdy
  have hi3 := scaled_exp_quad_det hκm (mul_pos C.sigmaT_pos hdx) (mul_pos hb_pos hdy)
  have hi4 := scaled_exp_quad_det hκm (mul_pos hb_pos hdx) (mul_pos C.sigmaT_pos hdy)
  dsimp only at hi1 hi2 hi3 hi4
  have hrxf_eq : Real.exp (-(Real.sqrt 3 * C.sigmaT / (2 * C.eps) * dx)) = rxf := by
    rw [hrxf_def]; congr 1; ring
  have hryf_eq : Real.exp (-(Real.sqrt 3 * C.sigmaT / (2 * C.eps) * dy)) = ryf := by
    rw [hryf_def]; congr 1; ring
  have hrxs_eq : Real.exp (-(lam / (2 * C.eps) * dx)) = rxs := by
    rw [hrxs_def]; congr 1; ring
  have hrys_eq : Real.exp (-(lam / (2 * C.eps) * dy)) = rys := by
    rw [hrys_def]; congr 1; ring
  have hrxf_m : Real.exp (-(Real.sqrt 3 / (2 * C.eps) * (C.sigmaT * dx))) = rxf := by
    rw [hrxf_def]; congr 1; ring
  have hryf_m : Real.exp (-(Real.sqrt 3 / (2 * C.eps) * (C.sigmaT * dy))) = ryf := by
    rw [hryf_def]; congr 1; ring
  have hrxs_m : Real.exp (-(Real.sqrt 3 / (2 * C.eps) * (b * dx))) = rxs := by
    rw [hrxs_def, hbm]; congr 1; ring
  have hrys_m : Real.exp (-(Real.sqrt 3 / (2 * C.eps) * (b * dy))) = rys := by
    rw [hrys_def, hbm]; congr 1; ring
  rw [hrxf_eq, hryf_eq] at hi1
  rw [hrxs_eq, hrys_eq] at hi2
  rw [hrxf_m, hrys_m] at hi3
  rw [hrxs_m, hryf_m] at hi4
  clear_value dx dy lam b rxf ryf rxs rys
  have hsb_sq : 0 < (C.sigmaT * b / 4) ^ 2 :=
    sq_pos_of_pos (div_pos (mul_pos C.sigmaT_pos hb_pos) (by norm_num))
  have hdet1 : ((dy * (1 - rxf ^ 2) * ryf + dx * rxf * (1 - ryf ^ 2)) / 16) ^ 2 <
      (dy / 16 * (1 - rxf ^ 4)) * (dx / 16 * (1 - ryf ^ 4)) :=
    calc ((dy * (1 - rxf ^ 2) * ryf + dx * rxf * (1 - ryf ^ 2)) / 16) ^ 2
        = (1 / 256) * (dy * (1 - rxf ^ 2) * ryf + dx * rxf * (1 - ryf ^ 2)) ^ 2 := by ring
      _ < (1 / 256) * (dx * dy * (1 - rxf ^ 4) * (1 - ryf ^ 4)) :=
          mul_lt_mul_of_pos_left hi1 (by norm_num)
      _ = (dy / 16 * (1 - rxf ^ 4)) * (dx / 16 * (1 - ryf ^ 4)) := by ring
  have hdet2 : (C.sigmaT * b / 4 * (dy * (1 - rxs ^ 2) * rys + dx * rxs * (1 - rys ^ 2))) ^ 2 <
      (C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) * (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) :=
    calc (C.sigmaT * b / 4 * (dy * (1 - rxs ^ 2) * rys + dx * rxs * (1 - rys ^ 2))) ^ 2
        = (C.sigmaT * b / 4) ^ 2 *
            (dy * (1 - rxs ^ 2) * rys + dx * rxs * (1 - rys ^ 2)) ^ 2 := by ring
      _ < (C.sigmaT * b / 4) ^ 2 * (dx * dy * (1 - rxs ^ 4) * (1 - rys ^ 4)) :=
          mul_lt_mul_of_pos_left hi2 hsb_sq
      _ = (C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) *
            (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) := by ring
  have hdet3 : ((b * dy * (1 - rxf ^ 2) * rys + C.sigmaT * dx * rxf * (1 - rys ^ 2)) / 8) ^ 2 <
      (dy / 16 * (1 - rxf ^ 4)) * (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) :=
    calc ((b * dy * (1 - rxf ^ 2) * rys + C.sigmaT * dx * rxf * (1 - rys ^ 2)) / 8) ^ 2
        = (1 / 64) *
            ((b * dy) * (1 - rxf ^ 2) * rys + (C.sigmaT * dx) * rxf * (1 - rys ^ 2)) ^ 2 := by ring
      _ < (1 / 64) * ((C.sigmaT * dx) * (b * dy) * (1 - rxf ^ 4) * (1 - rys ^ 4)) :=
          mul_lt_mul_of_pos_left hi3 (by norm_num)
      _ = (dy / 16 * (1 - rxf ^ 4)) * (C.sigmaT * b / 4 * dx * (1 - rys ^ 4)) := by ring
  have hdet4 : ((C.sigmaT * dy * (1 - rxs ^ 2) * ryf + b * dx * rxs * (1 - ryf ^ 2)) / 8) ^ 2 <
      (C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) * (dx / 16 * (1 - ryf ^ 4)) :=
    calc ((C.sigmaT * dy * (1 - rxs ^ 2) * ryf + b * dx * rxs * (1 - ryf ^ 2)) / 8) ^ 2
        = (1 / 64) *
            ((C.sigmaT * dy) * (1 - rxs ^ 2) * ryf + (b * dx) * rxs * (1 - ryf ^ 2)) ^ 2 := by ring
      _ < (1 / 64) * ((b * dx) * (C.sigmaT * dy) * (1 - rxs ^ 4) * (1 - ryf ^ 4)) :=
          mul_lt_mul_of_pos_left hi4 (by norm_num)
      _ = (C.sigmaT * b / 4 * dy * (1 - rxs ^ 4)) * (dx / 16 * (1 - ryf ^ 4)) := by ring
  have hsum_pos : 0 < (-Real.sqrt 3 / 4) * cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α := by
    rw [hflux_eq]
    exact sum4_pos_of_binQuad hd1 he1 hdet1 hdet2 hdet3 hdet4 (alpha8_not_all_pm_zero hα)
  have hneg_coeff : -Real.sqrt 3 / 4 < 0 := by linarith
  by_contra hge
  push Not at hge
  linarith [mul_nonpos_of_nonpos_of_nonneg hneg_coeff.le hge]

/-- Nonpositivity of `cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α` for all `α : Fin 8 → ℝ`
whenever `0 < C.sigmaA`. -/
theorem cellMidFluxQuad_snBalanced2D_one_nonpos {C : Cell2D} (hsa : 0 < C.sigmaA)
    (α : Fin 8 → ℝ) :
    cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α ≤ 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · exact (cellMidFluxQuad_snBalanced2D_one_neg hsa hα).le

/-- When `0 < C.sigmaA`, the single-cell midpoint quadratic flux vanishes if and only if `α = 0`. -/
@[simp]
theorem cellMidFluxQuad_snBalanced2D_one_eq_zero_iff {C : Cell2D} (hsa : 0 < C.sigmaA)
    (α : Fin 8 → ℝ) :
    cellMidFluxQuad C (snBalanced2D_one_cellBasis C) α = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hα ↦ by subst hα; simp⟩
  by_contra hα
  exact (cellMidFluxQuad_snBalanced2D_one_neg hsa hα).ne h0

/-! ### 3. Subset Flux Balance, Absorbing $S_1$ Meshes, and Non-Uniform Mesh Constructor -/

private lemma opp_left : Side2D.opp .left = .right := rfl
private lemma opp_right : Side2D.opp .right = .left := rfl
private lemma opp_bottom : Side2D.opp .bottom = .top := rfl
private lemma opp_top : Side2D.opp .top = .bottom := rfl
private lemma cellNeighbor?_left {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .left = if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none :=
  rfl
private lemma cellNeighbor?_right {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .right =
      if h : p.1.val < nx then some (⟨p.1.val + 1, by omega⟩, p.2) else none := rfl
private lemma cellNeighbor?_bottom {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .bottom =
      if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none := rfl
private lemma cellNeighbor?_top {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .top =
      if h : p.2.val < ny then some (p.1, ⟨p.2.val + 1, by omega⟩) else none := rfl
private lemma zero_psiL {q nx ny : ℕ} (j : Fin (ny + 1)) :
    (0 : BoundaryInflow2D q nx ny).psiL j = 0 := rfl
private lemma zero_psiR {q nx ny : ℕ} (j : Fin (ny + 1)) :
    (0 : BoundaryInflow2D q nx ny).psiR j = 0 := rfl
private lemma zero_psiB {q nx ny : ℕ} (i : Fin (nx + 1)) :
    (0 : BoundaryInflow2D q nx ny).psiB i = 0 := rfl
private lemma zero_psiT {q nx ny : ℕ} (i : Fin (nx + 1)) :
    (0 : BoundaryInflow2D q nx ny).psiT i = 0 := rfl

namespace Mesh2D

private noncomputable def sideMidFlux {q nx ny : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1)) (sd : Side2D) : ℝ :=
  let v := (G.basis p).eval (α p) (G.sideMidX p sd) (G.sideMidY p sd)
  match sd with
  | .right => (G.yNodes p.2.succ - G.yNodes p.2.castSucc) * ∑ m, Q.omega m * Q.c m * (v m) ^ 2
  | .left => -(G.yNodes p.2.succ - G.yNodes p.2.castSucc) * ∑ m, Q.omega m * Q.c m * (v m) ^ 2
  | .top => (G.xNodes p.1.succ - G.xNodes p.1.castSucc) * ∑ m, Q.omega m * Q.s m * (v m) ^ 2
  | .bottom => -(G.xNodes p.1.succ - G.xNodes p.1.castSucc) * ∑ m, Q.omega m * Q.s m * (v m) ^ 2

private lemma sum_sideMidFlux_eq_cellMidFluxQuad {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl))
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin 8 → ℝ) (p : Fin (nx + 1) × Fin (ny + 1)) :
    (∑ sd : Side2D, G.sideMidFlux α p sd) =
      cellMidFluxQuad (G.cells p) (G.basis p) (α p) := by
  have hsd : (Finset.univ : Finset Side2D) = {.left, .right, .bottom, .top} := rfl
  rw [hsd]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, sideMidFlux, sideMidX_left, sideMidX_right,
    sideMidX_bottom, sideMidX_top, sideMidY_left, sideMidY_right, sideMidY_bottom, sideMidY_top,
    ← G.cells_xL p, ← G.cells_xR p, ← G.cells_yB p, ← G.cells_yT p, ← (G.cells p).midX_def,
    ← (G.cells p).midY_def, cellMidFluxQuad_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma sideMidFlux_opp_eq_neg {q nx ny : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D} (hnb : cellNeighbor? p sd = some p')
    (hmatch : (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
      (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p') :
    G.sideMidFlux α p' sd.opp = -G.sideMidFlux α p sd := by
  have heval : (G.basis p').eval (α p') (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) =
      (G.basis p).eval (α p) (G.sideMidX p sd) (G.sideMidY p sd) := hmatch.symm
  cases sd
  · simp only [cellNeighbor?_left] at hnb; split_ifs at hnb with hlt
    injection hnb with hp'; subst hp'
    rw [opp_left] at heval ⊢; dsimp only [sideMidFlux]; rw [heval]; ring
  · simp only [cellNeighbor?_right] at hnb; split_ifs at hnb with hlt
    injection hnb with hp'; subst hp'
    rw [opp_right] at heval ⊢; dsimp only [sideMidFlux]; rw [heval]; ring
  · simp only [cellNeighbor?_bottom] at hnb; split_ifs at hnb with hlt
    injection hnb with hp'; subst hp'
    rw [opp_bottom] at heval ⊢; dsimp only [sideMidFlux]; rw [heval]; ring
  · simp only [cellNeighbor?_top] at hnb; split_ifs at hnb with hlt
    injection hnb with hp'; subst hp'
    rw [opp_top] at heval ⊢; dsimp only [sideMidFlux]; rw [heval]; ring

private lemma sideMidFlux_nonneg_of_dirIn_zero {q nx ny : ℕ} {Q : BalancedQuad2D q}
    (G : Mesh2D q nx ny Q) (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1)) (sd : Side2D)
    (hin : dirInMatrix Q (G.basis p) (G.sideMidX p sd) (G.sideMidY p sd) sd *ᵥ α p = 0) :
    0 ≤ G.sideMidFlux α p sd := by
  have hdx : 0 ≤ G.xNodes p.1.succ - G.xNodes p.1.castSucc :=
    sub_nonneg.mpr (G.xNodes_strictMono p.1.castSucc_lt_succ).le
  have hdy : 0 ≤ G.yNodes p.2.succ - G.yNodes p.2.castSucc :=
    sub_nonneg.mpr (G.yNodes_strictMono p.2.castSucc_lt_succ).le
  cases sd
  · simp only [dirInMatrix_left] at hin
    have h0 : ∀ i : Fin q,
        (G.basis p).eval (α p) (G.sideMidX p .left) (G.sideMidY p .left) (Q.posCIdx i) = 0 :=
      fun i ↦ by simpa using congrFun hin i
    simp only [sideMidFlux, Q.sum_c_split, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, zero_add, neg_mul]
    refine neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hdy (Finset.sum_nonpos fun i _ ↦ ?_))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Q.omega_pos _).le (Q.c_negCIdx_neg i).le) (sq_nonneg _)
  · simp only [dirInMatrix_right] at hin
    have h0 : ∀ i : Fin q,
        (G.basis p).eval (α p) (G.sideMidX p .right) (G.sideMidY p .right) (Q.negCIdx i) = 0 :=
      fun i ↦ by simpa using congrFun hin i
    simp only [sideMidFlux, Q.sum_c_split, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_nonneg hdy (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Q.omega_pos _).le (Q.c_posCIdx_pos i).le) (sq_nonneg _))
  · simp only [dirInMatrix_bottom] at hin
    have h0 : ∀ i : Fin q,
        (G.basis p).eval (α p) (G.sideMidX p .bottom) (G.sideMidY p .bottom) (Q.posSIdx i) = 0 :=
      fun i ↦ by simpa using congrFun hin i
    simp only [sideMidFlux, Q.sum_s_split, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, zero_add, neg_mul]
    refine neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hdx (Finset.sum_nonpos fun i _ ↦ ?_))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Q.omega_pos _).le (Q.s_negSIdx_neg i).le) (sq_nonneg _)
  · simp only [dirInMatrix_top] at hin
    have h0 : ∀ i : Fin q,
        (G.basis p).eval (α p) (G.sideMidX p .top) (G.sideMidY p .top) (Q.negSIdx i) = 0 :=
      fun i ↦ by simpa using congrFun hin i
    simp only [sideMidFlux, Q.sum_s_split, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_nonneg hdx (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Q.omega_pos _).le (Q.s_posSIdx_pos i).le) (sq_nonneg _))

/-- On any cell subset `S`, if interior edges between cells of `S` satisfy full midpoint continuity
and all remaining sides of `S` have zero incoming flux (`dirInMatrix ... = 0`), then the sum of
single-cell midpoint fluxes over `S` equals the total outward boundary flux on `∂S` and is
nonnegative. -/
theorem sum_cellMidFluxQuad_nonneg_of_inflow_zero {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl))
    (S : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin 8 → ℝ)
    (hint : ∀ p ∈ S, ∀ p' ∈ S, ∀ sd : Side2D, cellNeighbor? p sd = some p' →
      (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
        (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p')
    (hbdy : ∀ p ∈ S, ∀ sd : Side2D, (∀ p' ∈ S, cellNeighbor? p sd ≠ some p') →
      dirInMatrix (snBalanced2D (N := 1) le_rfl) (G.basis p) (G.sideMidX p sd)
        (G.sideMidY p sd) sd *ᵥ α p = 0) :
    0 ≤ ∑ p ∈ S, cellMidFluxQuad (G.cells p) (G.basis p) (α p) := by
  simp_rw [← G.sum_sideMidFlux_eq_cellMidFluxQuad α]
  rw [← Finset.sum_product']
  let E := S ×ˢ (Finset.univ : Finset Side2D)
  let P : (Fin (nx + 1) × Fin (ny + 1)) × Side2D → Prop :=
    fun e ↦ ∃ p' ∈ S, cellNeighbor? e.1 e.2 = some p'
  classical
  rw [← Finset.sum_filter_add_sum_filter_not E P]
  have hint_zero : (∑ e ∈ E.filter P, G.sideMidFlux α e.1 e.2) = 0 := by
    have hneg_sum : (∑ e ∈ E.filter P, G.sideMidFlux α e.1 e.2) =
        ∑ e' ∈ E.filter P, -G.sideMidFlux α e'.1 e'.2 := by
      refine Finset.sum_bij
        (fun e he ↦
          ((cellNeighbor? e.1 e.2).get (by
            rcases (Finset.mem_filter.mp he).2 with ⟨p', _, hp'⟩; simp [hp']), e.2.opp))
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun e' he' ↦ ?_) (fun e he ↦ ?_)
      · rcases Finset.mem_filter.mp he with ⟨heE, p', hp'S, hp'⟩
        have hpS : e.1 ∈ S := (Finset.mem_product.mp heE).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa [hp'] using hp'S,
          Finset.mem_univ _⟩, e.1, hpS, ?_⟩
        simpa [hp'] using cellNeighbor?_eq_some_iff_opp.mp hp'
      · rcases Prod.mk.inj heq with ⟨hq, hsd⟩
        have hsd' : e₁.2 = e₂.2 := by simpa using congrArg Side2D.opp hsd
        rcases (Finset.mem_filter.mp he₁).2 with ⟨p₁, _, hp₁⟩
        rcases (Finset.mem_filter.mp he₂).2 with ⟨p₂, _, hp₂⟩
        have hp12 : p₁ = p₂ := by simpa [hp₁, hp₂] using hq
        subst hp12
        have hop1 := cellNeighbor?_eq_some_iff_opp.mp hp₁
        rw [hsd'] at hop1
        exact Prod.ext (Option.some.inj (hop1.symm.trans (cellNeighbor?_eq_some_iff_opp.mp hp₂)))
          hsd'
      · rcases Finset.mem_filter.mp he' with ⟨he'E, p, hpS, hp⟩
        have hp'S : e'.1 ∈ S := (Finset.mem_product.mp he'E).1
        have hop := cellNeighbor?_eq_some_iff_opp.mp hp
        refine ⟨(p, e'.2.opp), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpS, Finset.mem_univ _⟩, e'.1, hp'S, hop⟩, ?_⟩
        ext <;> simp [hop]
      · rcases Finset.mem_filter.mp he with ⟨heE, p', hp'S, hp'⟩
        have hpS : e.1 ∈ S := (Finset.mem_product.mp heE).1
        have hfl := G.sideMidFlux_opp_eq_neg α hp' (hint e.1 hpS p' hp'S e.2 hp')
        dsimp only; simp only [hp', Option.get_some]; linarith
    rw [Finset.sum_neg_distrib] at hneg_sum
    linarith
  have hbdy_nn : 0 ≤ ∑ e ∈ E.filter (fun x ↦ ¬P x), G.sideMidFlux α e.1 e.2 := by
    refine Finset.sum_nonneg fun e he ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨heE, hnotP⟩
    have hpS : e.1 ∈ S := (Finset.mem_product.mp heE).1
    exact G.sideMidFlux_nonneg_of_dirIn_zero α e.1 e.2
      (hbdy e.1 hpS e.2 fun p' hp'S hnb ↦ hnotP ⟨p', hp'S, hnb⟩)
  linarith

/-- Predicate characterizing a 2D four-direction (`N = 1`) $S_N$ mesh whose cells all have strictly
positive absorption `0 < σ_{a,p}` and canonical closed-form eigenbasis
`snBalanced2D_one_cellBasis`. -/
def IsAbsorbingSnOne {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) : Prop :=
  (∀ p, 0 < (G.cells p).sigmaA) ∧ ∀ p, G.basis p = snBalanced2D_one_cellBasis (G.cells p)

/-- Unfolding formula for `Mesh2D.IsAbsorbingSnOne`. -/
theorem isAbsorbingSnOne_def {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) :
    G.IsAbsorbingSnOne =
      ((∀ p, 0 < (G.cells p).sigmaA) ∧
        ∀ p, G.basis p = snBalanced2D_one_cellBasis (G.cells p)) := rfl

@[simp, grind =]
theorem isAbsorbingSnOne_iff {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) :
    G.IsAbsorbingSnOne ↔
      (∀ p, 0 < (G.cells p).sigmaA) ∧ ∀ p, G.basis p = snBalanced2D_one_cellBasis (G.cells p) :=
  Iff.rfl

/-- General non-uniform `Mesh2D` constructor for the four-direction (`N = 1`) balanced 2D $S_N$
quadrature rule `snBalanced2D` on arbitrary strictly increasing horizontal and vertical grid
coordinates `xNodes`, `yNodes` and arbitrary cellwise cross sections `(sigmaT, sigmaA, eps)`. -/
noncomputable def mkSnOne {nx ny : ℕ}
    (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes)
    (sigmaT sigmaA eps : Fin (nx + 1) × Fin (ny + 1) → ℝ)
    (hT : ∀ p, 0 < sigmaT p) (hA : ∀ p, 0 ≤ sigmaA p) (heps : ∀ p, 0 < eps p) :
    Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl) where
  xNodes := xNodes
  xNodes_strictMono := hx
  yNodes := yNodes
  yNodes_strictMono := hy
  cells p :=
    { xL := xNodes p.1.castSucc, xR := xNodes p.1.succ
      yB := yNodes p.2.castSucc, yT := yNodes p.2.succ
      sigmaT := sigmaT p, sigmaA := sigmaA p, eps := eps p
      xL_lt_xR := hx p.1.castSucc_lt_succ
      yB_lt_yT := hy p.2.castSucc_lt_succ
      sigmaT_pos := hT p, sigmaA_nonneg := hA p, eps_pos := heps p }
  cells_xL _ := rfl
  cells_xR _ := rfl
  cells_yB _ := rfl
  cells_yT _ := rfl
  basis _ := snBalanced2D_one_cellBasis _

@[simp]
theorem mkSnOne_xNodes {nx ny : ℕ} (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes) (sigmaT sigmaA eps) (hT hA heps) :
    (mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).xNodes = xNodes := rfl

@[simp]
theorem mkSnOne_yNodes {nx ny : ℕ} (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes) (sigmaT sigmaA eps) (hT hA heps) :
    (mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).yNodes = yNodes := rfl

@[simp]
theorem mkSnOne_sigmaA {nx ny : ℕ} (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes) (sigmaT sigmaA eps) (hT hA heps)
    (p : Fin (nx + 1) × Fin (ny + 1)) :
    ((mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).cells p).sigmaA = sigmaA p := rfl

@[simp]
theorem mkSnOne_basis {nx ny : ℕ} (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes) (sigmaT sigmaA eps) (hT hA heps)
    (p : Fin (nx + 1) × Fin (ny + 1)) :
    (mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).basis p =
      snBalanced2D_one_cellBasis
        ((mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).cells p) := rfl

/-- Every `Mesh2D.mkSnOne` mesh with `∀ p, 0 < sigmaA p` satisfies `IsAbsorbingSnOne`. -/
theorem mkSnOne_isAbsorbingSnOne {nx ny : ℕ}
    (xNodes : Fin (nx + 2) → ℝ) (hx : StrictMono xNodes)
    (yNodes : Fin (ny + 2) → ℝ) (hy : StrictMono yNodes)
    (sigmaT sigmaA eps : Fin (nx + 1) × Fin (ny + 1) → ℝ)
    (hT : ∀ p, 0 < sigmaT p) (hA : ∀ p, 0 ≤ sigmaA p) (heps : ∀ p, 0 < eps p)
    (hA_pos : ∀ p, 0 < sigmaA p) :
    (mkSnOne xNodes hx yNodes hy sigmaT sigmaA eps hT hA heps).IsAbsorbingSnOne :=
  ⟨hA_pos, fun _ ↦ rfl⟩

/-- Every `Mesh2D.uniformSnOne` mesh with `∀ p, 0 < sigmaA p` satisfies `IsAbsorbingSnOne`. -/
theorem uniformSnOne_isAbsorbingSnOne {nx ny : ℕ}
    (sigmaT sigmaA eps : Fin (nx + 1) × Fin (ny + 1) → ℝ)
    (hT : ∀ p, 0 < sigmaT p) (hA : ∀ p, 0 ≤ sigmaA p) (heps : ∀ p, 0 < eps p)
    (hA_pos : ∀ p, 0 < sigmaA p) :
    (uniformSnOne nx ny sigmaT sigmaA eps hT hA heps).IsAbsorbingSnOne :=
  ⟨hA_pos, fun _ ↦ rfl⟩

/-- Subset kernel vanishing: on any subset `S` of cells equipped with strictly absorbing
`snBalanced2D_one_cellBasis` bases, interior midpoint continuity inside `S` and homogeneous zero
inflow on `∂S` force `α p = 0` for every `p ∈ S`. -/
theorem eq_zero_on_subset_of_absorbing_cells {nx ny : ℕ}
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl))
    (S : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hS : ∀ p ∈ S, 0 < (G.cells p).sigmaA ∧ G.basis p = snBalanced2D_one_cellBasis (G.cells p))
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin 8 → ℝ)
    (hint : ∀ p ∈ S, ∀ p' ∈ S, ∀ sd : Side2D, cellNeighbor? p sd = some p' →
      (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
        (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p')
    (hbdy : ∀ p ∈ S, ∀ sd : Side2D, (∀ p' ∈ S, cellNeighbor? p sd ≠ some p') →
      dirInMatrix (snBalanced2D (N := 1) le_rfl) (G.basis p) (G.sideMidX p sd)
        (G.sideMidY p sd) sd *ᵥ α p = 0) :
    ∀ p ∈ S, α p = 0 := by
  have hsum_nn := G.sum_cellMidFluxQuad_nonneg_of_inflow_zero S α hint hbdy
  have hterm_np : ∀ p ∈ S, cellMidFluxQuad (G.cells p) (G.basis p) (α p) ≤ 0 := fun p hp ↦ by
    obtain ⟨hsa, hB⟩ := hS p hp
    rw [hB]
    exact cellMidFluxQuad_snBalanced2D_one_nonpos hsa (α p)
  have hsum_zero : (∑ p ∈ S, cellMidFluxQuad (G.cells p) (G.basis p) (α p)) = 0 :=
    le_antisymm (Finset.sum_nonpos hterm_np) hsum_nn
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonpos hterm_np).mp hsum_zero
  intro p hp
  obtain ⟨hsa, hB⟩ := hS p hp
  have hp0 := hall_zero p hp
  rw [hB] at hp0
  exact (cellMidFluxQuad_snBalanced2D_one_eq_zero_iff hsa (α p)).mp hp0

/-- Specialization of `eq_zero_on_subset_of_absorbing_cells` when `G.IsAbsorbingSnOne` holds on the
entire mesh. -/
theorem eq_zero_on_subset_of_isAbsorbingSnOne {nx ny : ℕ}
    {G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hG : G.IsAbsorbingSnOne)
    (S : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin 8 → ℝ)
    (hint : ∀ p ∈ S, ∀ p' ∈ S, ∀ sd : Side2D, cellNeighbor? p sd = some p' →
      (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
        (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p')
    (hbdy : ∀ p ∈ S, ∀ sd : Side2D, (∀ p' ∈ S, cellNeighbor? p sd ≠ some p') →
      dirInMatrix (snBalanced2D (N := 1) le_rfl) (G.basis p) (G.sideMidX p sd)
        (G.sideMidY p sd) sd *ᵥ α p = 0) :
    ∀ p ∈ S, α p = 0 :=
  G.eq_zero_on_subset_of_absorbing_cells S (fun p _ ↦ ⟨hG.1 p, hG.2 p⟩) α hint hbdy

/-! ### 4. Unconditional Global Well-Posedness and Case II Exterior Well-Posedness -/

/-- Homogeneous kernel triviality for the global 2D $S_1$ TFPM system on any absorbing mesh:
`G.IsGlobalSolution 0 α` implies `α = 0`. -/
theorem isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne {nx ny : ℕ}
    {G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hG : G.IsAbsorbingSnOne)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin 8 → ℝ) (hsol : G.IsGlobalSolution 0 α) :
    α = 0 := by
  rcases hsol with ⟨hL, hR, hB, hT, hV, hH⟩
  have hx0 : (0 : Fin (nx + 1)).castSucc = (0 : Fin (nx + 2)) := rfl
  have hy0 : (0 : Fin (ny + 1)).castSucc = (0 : Fin (ny + 2)) := rfl
  have hxN : (Fin.last nx).succ = Fin.last (nx + 1) := Fin.ext (by simp)
  have hyN : (Fin.last ny).succ = Fin.last (ny + 1) := Fin.ext (by simp)
  have hpos_int : ∀ p p' : Fin (nx + 1) × Fin (ny + 1), ∀ sd : Side2D,
      sd.isPosDir = true → cellNeighbor? p sd = some p' →
        (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
          (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p' := by
    intro p p' sd hpos hnb
    cases sd
    · cases hpos
    · simp only [cellNeighbor?_right] at hnb; split_ifs at hnb with hi
      injection hnb with hp'; let i : Fin nx := ⟨p.1.val, hi⟩
      have hp1 : p = (i.castSucc, p.2) := Prod.ext (Fin.ext rfl) rfl
      have hp2 : p' = (i.succ, p.2) := by subst hp'; exact Prod.ext (Fin.ext rfl) rfl
      rw [hp1, hp2]; simpa [opp_right, G.cells_midY] using hV i p.2
    · cases hpos
    · simp only [cellNeighbor?_top] at hnb; split_ifs at hnb with hj
      injection hnb with hp'; let j : Fin ny := ⟨p.2.val, hj⟩
      have hp1 : p = (p.1, j.castSucc) := Prod.ext rfl (Fin.ext rfl)
      have hp2 : p' = (p.1, j.succ) := by subst hp'; exact Prod.ext rfl (Fin.ext rfl)
      rw [hp1, hp2]; simpa [opp_top, G.cells_midX] using hH p.1 j
  have hall := G.eq_zero_on_subset_of_isAbsorbingSnOne hG Finset.univ α
    (fun p _ p' _ sd hnb ↦ by
      cases hpos : sd.isPosDir
      · have hopp : sd.opp.isPosDir = true := by rw [Side2D.isPosDir_opp, hpos]; rfl
        simpa [Side2D.opp_opp] using
          (hpos_int p' p sd.opp hopp (cellNeighbor?_eq_some_iff_opp.mp hnb)).symm
      · exact hpos_int p p' sd hpos hnb)
    (fun ⟨i, j⟩ _ sd hnone_univ ↦ by
      have hnone : cellNeighbor? (i, j) sd = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun p' ↦ hnone_univ p' (Finset.mem_univ p')
      cases sd <;> simp only [cellNeighbor?_left, cellNeighbor?_right, cellNeighbor?_bottom,
          cellNeighbor?_top, dite_eq_right_iff, reduceCtorEq, imp_false, not_lt] at hnone
      · obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hnone)
        simpa [hx0, ← G.cells_midY (0, j), zero_psiL] using hL j
      · obtain rfl : i = Fin.last nx := Fin.ext (by simp; omega)
        simpa [hxN, ← G.cells_midY (Fin.last nx, j), zero_psiR] using hR j
      · obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hnone)
        simpa [hy0, ← G.cells_midX (i, 0), zero_psiB] using hB i
      · obtain rfl : j = Fin.last ny := Fin.ext (by simp; omega)
        simpa [hyN, ← G.cells_midX (i, Fin.last ny), zero_psiT] using hT i)
  ext p k
  exact congrFun (hall p (Finset.mem_univ p)) k

/-- Unconditional global unique solvability of the 2D four-direction (`N = 1`) $S_N$ TFPM
boundary/interface problem on any absorbing Cartesian mesh `G.IsAbsorbingSnOne`: every exterior
boundary inflow `bdy` admits a unique global TFPM solution `α`. -/
theorem existsUnique_isGlobalSolution_of_isAbsorbingSnOne {nx ny : ℕ}
    {G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hG : G.IsAbsorbingSnOne)
    (bdy : BoundaryInflow2D (1 * (1 + 1)) nx ny) :
    ∃! α, G.IsGlobalSolution bdy α :=
  G.existsUnique_isGlobalSolution_of_trivial_kernel
    (G.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG) bdy

end Mesh2D

namespace LayerDecomp2D

private lemma mulVec_cellBlockMat_eval {nx ny L q : ℕ} (D : LayerDecomp2D nx ny L)
    {ι : Type*} {m n : ℕ} {s : Fin (L + 1)} (equiv : ι × Fin m ≃ Fin n)
    (cell : ι → D.cellsInLayer s) (M : ι → Matrix (Fin m) (Fin (2 * (2 * q))) ℝ)
    (β : Fin (D.lBeta q s) → ℝ) (a : ι) (r : Fin m) :
    (D.cellBlockMat s equiv cell M *ᵥ β) (equiv (a, r)) =
      (M a *ᵥ D.extractCell β (cell a)) r := by
  have hrow : D.cellBlockMat s equiv cell M (equiv (a, r)) =
      D.cellBlockRow s (cell a) (M a r) := by
    ext col
    change (let ar := equiv.symm (equiv (a, r));
      D.cellBlockRow s (cell ar.1) (M ar.1 ar.2)) col = _
    rw [Equiv.symm_apply_apply]
  change dotProduct (D.cellBlockMat s equiv cell M (equiv (a, r))) β = _
  rw [hrow]
  simp only [dotProduct]
  rw [← (D.betaEquiv q s).sum_comp]
  have hbody : ∀ pk : D.cellsInLayer s × Fin (2 * (2 * q)),
      D.cellBlockRow s (cell a) (M a r) (D.betaEquiv q s pk) =
        if pk.1 = cell a then M a r pk.2 else 0 := fun pk ↦ by
    change (let pk' := (D.betaEquiv q s).symm (D.betaEquiv q s pk);
      if pk'.1 = cell a then M a r pk'.2 else 0) = _
    rw [Equiv.symm_apply_apply]
  simp_rw [hbody, Fintype.sum_prod_type]
  have hite : ∀ p' : D.cellsInLayer s,
      (∑ k, (if p' = cell a then M a r k else 0) * β (D.betaEquiv q s (p', k))) =
        if p' = cell a then ∑ k, M a r k * D.extractCell β (cell a) k else 0 := fun p' ↦ by
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hite]
  simp [Matrix.mulVec, dotProduct]

private lemma cellNeighbor?_intraLeft {nx ny L : ℕ} (D : LayerDecomp2D nx ny L) {s : Fin (L + 1)}
    (e : D.intraEdges s) :
    cellNeighbor? (D.intraLeftCell e).1 e.1.2 = some (D.intraRightCell e).1 := by
  rcases (D.mem_intraEdges_iff.mp e.2).1.2 with ⟨p', hp', _⟩
  change cellNeighbor? e.1.1 e.1.2 = some ((cellNeighbor? e.1.1 e.1.2).get _)
  simp [hp']

private lemma cellNeighbor?_interCurr {nx ny L : ℕ} (D : LayerDecomp2D nx ny L) {j : Fin L}
    (e : D.interEdges j) :
    cellNeighbor? (D.interCurrCell e).1 e.1.2 = some (D.interNextCell e).1 := by
  rcases (D.mem_interEdges_iff.mp e.2).2 with ⟨p', hp', _⟩
  change cellNeighbor? e.1.1 e.1.2 = some ((cellNeighbor? e.1.1 e.1.2).get _)
  simp [hp']

/-- Homogeneous kernel triviality for the Case II exterior layer subsystem whenever all exterior
cells (`D.layerOf p ≠ 0`) have strictly positive absorption and canonical `snBalanced2D` ($N = 1$)
eigenbases. -/
theorem isExteriorSolution_zero_eq_zero_of_absorbing_exterior {nx ny L : ℕ}
    (D : LayerDecomp2D nx ny L)
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) (hL : 0 < L)
    (hext : ∀ p, D.layerOf p ≠ 0 →
      0 < (G.cells p).sigmaA ∧ G.basis p = snBalanced2D_one_cellBasis (G.cells p))
    (β : D.ExteriorVec (1 * (1 + 1))) (hsol : D.IsExteriorSolution G hL 0 0 β) :
    β = 0 := by
  rcases hsol with ⟨hB, hD, hA0, hA⟩
  let Q1 := snBalanced2D (N := 1) le_rfl
  let βFull : ∀ s : Fin (L + 1), Fin (D.lBeta (1 * (1 + 1)) s) → ℝ :=
    fun s ↦ if hs : s = 0 then 0 else β ⟨s, hs⟩
  let α := D.unpackLayers βFull
  have hpack : ∀ (s : Fin (L + 1)) (hs : s ≠ 0), D.packLayer α s = β ⟨s, hs⟩ := fun s hs ↦ by
    rw [D.packLayer_unpackLayers]
    dsimp only [βFull]
    split_ifs with h0
    · exact absurd h0 hs
    · rfl
  let S := Finset.univ.filter fun p : Fin (nx + 1) × Fin (ny + 1) ↦ D.layerOf p ≠ 0
  have hinter_match : ∀ {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D},
      D.layerOf p ≠ 0 → cellNeighbor? p sd = some p' → (D.layerOf p').val = (D.layerOf p).val + 1 →
        (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
          (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p' := by
    intro p p' sd hp0 hnb hup
    have hj_pos : 0 < (D.layerOf p).val := Nat.pos_of_ne_zero fun h0 ↦ hp0 (Fin.ext h0)
    let j : Fin L := ⟨(D.layerOf p).val, by have := (D.layerOf p').isLt; omega⟩
    have he : (p, sd) ∈ D.interEdges j :=
      D.mem_interEdges_iff.mpr ⟨Fin.ext rfl, p', hnb, by simpa [j] using hup⟩
    ext m
    have hm := congrFun (hA ⟨j, hj_pos⟩) (D.interRowEquiv (1 * (1 + 1)) j (⟨(p, sd), he⟩, m))
    change (D.cellBlockMat j.castSucc _ D.interCurrCell _ *ᵥ _) _ =
      (D.cellBlockMat j.succ _ D.interNextCell _ *ᵥ _) _ at hm
    rw [D.mulVec_cellBlockMat_eval, D.mulVec_cellBlockMat_eval] at hm
    have h1 : β ⟨j.castSucc, Fin.ne_of_gt (Fin.lt_def.mpr hj_pos)⟩ = D.packLayer α j.castSucc :=
      (hpack j.castSucc (Fin.ne_of_gt (Fin.lt_def.mpr hj_pos))).symm
    have h2 : β ⟨j.succ, Fin.succ_ne_zero j⟩ = D.packLayer α j.succ :=
      (hpack j.succ (Fin.succ_ne_zero j)).symm
    rw [h1, h2, D.extractCell_packLayer, D.extractCell_packLayer] at hm
    have hp' : (D.interNextCell ⟨(p, sd), he⟩).1 = p' :=
      Option.some.inj ((D.cellNeighbor?_interCurr ⟨(p, sd), he⟩).symm.trans hnb)
    have hp_curr : (D.interCurrCell ⟨(p, sd), he⟩).1 = p := rfl
    rw [hp_curr, hp'] at hm
    exact hm
  have hint_pos : ∀ {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D},
      p ∈ S → p' ∈ S → sd.isPosDir = true → cellNeighbor? p sd = some p' →
        (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
          (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p' := by
    intro p p' sd hpS hp'S hpos hnb
    have hp0 : D.layerOf p ≠ 0 := (Finset.mem_filter.mp hpS).2
    have hp'0 : D.layerOf p' ≠ 0 := (Finset.mem_filter.mp hp'S).2
    obtain ⟨hmx, hmy⟩ := G.sideMid_eq_of_cellNeighbor? hnb
    have htri := D.adj_tridiag p p' (adjCell2D_of_cellNeighbor? hnb)
    by_cases hsame : (D.layerOf p).val = (D.layerOf p').val
    · have he : (p, sd) ∈ D.intraEdges (D.layerOf p) :=
        D.mem_intraEdges_iff.mpr ⟨⟨rfl, p', hnb, Fin.ext hsame.symm⟩, hpos⟩
      ext m
      have hm := congrFun (hD ⟨D.layerOf p, hp0⟩)
        (D.intraRowEquiv (1 * (1 + 1)) (D.layerOf p) (⟨(p, sd), he⟩, m))
      change ((D.cellBlockMat (D.layerOf p) _ D.intraLeftCell _ -
        D.cellBlockMat (D.layerOf p) _ D.intraRightCell _) *ᵥ _) _ = 0 at hm
      simp only [Matrix.sub_mulVec, Pi.sub_apply, D.mulVec_cellBlockMat_eval,
        ← hpack (D.layerOf p) hp0, D.extractCell_packLayer] at hm
      have hp_l : (D.intraLeftCell ⟨(p, sd), he⟩).1 = p := rfl
      have hp_r : (D.intraRightCell ⟨(p, sd), he⟩).1 = p' :=
        Option.some.inj ((D.cellNeighbor?_intraLeft ⟨(p, sd), he⟩).symm.trans hnb)
      rw [hp_l, hp_r] at hm
      rw [hmx, hmy]
      exact sub_eq_zero.mp hm
    · by_cases hup : (D.layerOf p').val = (D.layerOf p).val + 1
      · exact hinter_match hp0 hnb hup
      · simpa [Side2D.opp_opp] using
          (hinter_match hp'0 (cellNeighbor?_eq_some_iff_opp.mp hnb) (by omega)).symm
  have hall := G.eq_zero_on_subset_of_absorbing_cells S
    (fun p hp ↦ hext p (Finset.mem_filter.mp hp).2) α
    (fun p hp p' hp' sd hnb ↦ by
      cases hpos : sd.isPosDir
      · have hopp : sd.opp.isPosDir = true := by rw [Side2D.isPosDir_opp, hpos]; rfl
        simpa [Side2D.opp_opp] using
          (hint_pos hp' hp hopp (cellNeighbor?_eq_some_iff_opp.mp hnb)).symm
      · exact hint_pos hp hp' hpos hnb)
    (fun p hpS sd hnotS ↦ by
      have hp0 : D.layerOf p ≠ 0 := (Finset.mem_filter.mp hpS).2
      cases hnb : cellNeighbor? p sd with
      | none =>
        have he : (p, sd) ∈ D.bdySides (D.layerOf p) := D.mem_bdySides_iff.mpr ⟨rfl, hnb⟩
        ext r
        have hr := congrFun (hB ⟨D.layerOf p, hp0⟩)
          (D.bdyRowEquiv (1 * (1 + 1)) (D.layerOf p) (⟨(p, sd), he⟩, r))
        change (D.cellBlockMat (D.layerOf p) _ D.bdyCell _ *ᵥ _) _ = 0 at hr
        rw [D.mulVec_cellBlockMat_eval, ← hpack (D.layerOf p) hp0, D.extractCell_packLayer] at hr
        exact hr
      | some q =>
        have hq0 : D.layerOf q = 0 := by
          by_contra hq_ne
          exact hnotS q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ne⟩) hnb
        have htri := D.adj_tridiag p q (adjCell2D_of_cellNeighbor? hnb)
        have hp_val : (D.layerOf p).val = 1 := by
          have hne0 : (D.layerOf p).val ≠ 0 := fun h0 ↦ hp0 (Fin.ext h0)
          have hq_val : (D.layerOf q).val = 0 := by rw [hq0]; rfl
          omega
        let j0 : Fin L := ⟨0, hL⟩
        have hop := cellNeighbor?_eq_some_iff_opp.mp hnb
        have he : (q, sd.opp) ∈ D.interEdges j0 :=
          D.mem_interEdges_iff.mpr ⟨Fin.ext (by simp [hq0, j0]), p, hop, hp_val⟩
        ext r
        have hr := congrFun hA0 (D.halfInterRowEquiv (1 * (1 + 1)) j0 (⟨(q, sd.opp), he⟩, r))
        change (D.cellBlockMat j0.succ _ D.interNextCell _ *ᵥ _) _ = 0 at hr
        rw [D.mulVec_cellBlockMat_eval, ← hpack j0.succ (Fin.succ_ne_zero j0),
          D.extractCell_packLayer] at hr
        have hp_next : (D.interNextCell ⟨(q, sd.opp), he⟩).1 = p :=
          Option.some.inj ((D.cellNeighbor?_interCurr ⟨(q, sd.opp), he⟩).symm.trans hop)
        rw [hp_next] at hr
        simpa [Side2D.opp_opp, dirInMatrix_def] using hr)
  ext s col
  obtain ⟨⟨⟨p, hp_mem⟩, k⟩, rfl⟩ := (D.betaEquiv (1 * (1 + 1)) s.1).surjective col
  have hpS : p ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (D.mem_cellsInLayer.mp hp_mem) ▸ s.2⟩
  have hβ_eq : β s (D.betaEquiv (1 * (1 + 1)) s.1 (⟨p, hp_mem⟩, k)) = α p k := by
    rw [← hpack s.1 s.2]
    simp [packLayer_def]
  rw [hβ_eq, hall p hpS]
  rfl

/-- Unconditional unique solvability of the Case II exterior subsystem whenever all exterior cells
(`D.layerOf p ≠ 0`) have strictly positive absorption and canonical `snBalanced2D` ($N = 1$)
eigenbases (allowing arbitrary cross sections inside `Ω_0`). -/
theorem existsUnique_exteriorSolution_of_absorbing_exterior {nx ny L : ℕ}
    (D : LayerDecomp2D nx ny L)
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) (hL : 0 < L)
    (hext : ∀ p, D.layerOf p ≠ 0 →
      0 < (G.cells p).sigmaA ∧ G.basis p = snBalanced2D_one_cellBasis (G.cells p))
    (bB : ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB (1 * (1 + 1)) s.1) → ℝ)
    (g₀ : Fin (D.lHalfInter (1 * (1 + 1)) ⟨0, hL⟩) → ℝ) :
    ∃! β, D.IsExteriorSolution G hL bB g₀ β :=
  D.existsUnique_exteriorSolution_of_trivial_kernel G hL
    (D.isExteriorSolution_zero_eq_zero_of_absorbing_exterior G hL hext) bB g₀

/-- Homogeneous kernel triviality for the Case II exterior layer subsystem on any absorbing 2D
$S_1$ mesh `G.IsAbsorbingSnOne`. -/
theorem isExteriorSolution_zero_eq_zero_of_isAbsorbingSnOne {nx ny L : ℕ}
    (D : LayerDecomp2D nx ny L)
    {G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hL : 0 < L)
    (hG : G.IsAbsorbingSnOne) (β : D.ExteriorVec (1 * (1 + 1)))
    (hsol : D.IsExteriorSolution G hL 0 0 β) :
    β = 0 :=
  D.isExteriorSolution_zero_eq_zero_of_absorbing_exterior G hL (fun p _ ↦ ⟨hG.1 p, hG.2 p⟩) β hsol

/-- Unconditional unique solvability of the Case II exterior layer subsystem on any absorbing 2D
$S_1$ mesh `G.IsAbsorbingSnOne`: every exterior boundary inflow `bB` and outgoing `Ω_0` flux `g₀`
admits a unique exterior layer solution `β`. -/
theorem existsUnique_exteriorSolution_of_isAbsorbingSnOne {nx ny L : ℕ}
    (D : LayerDecomp2D nx ny L)
    {G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hL : 0 < L)
    (hG : G.IsAbsorbingSnOne)
    (bB : ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB (1 * (1 + 1)) s.1) → ℝ)
    (g₀ : Fin (D.lHalfInter (1 * (1 + 1)) ⟨0, hL⟩) → ℝ) :
    ∃! β, D.IsExteriorSolution G hL bB g₀ β :=
  D.existsUnique_exteriorSolution_of_absorbing_exterior G hL (fun p _ ↦ ⟨hG.1 p, hG.2 p⟩) bB g₀

end LayerDecomp2D

/-! ### 5. Sharpness Counterexample at $\sigma_a = 0, N = 1$ and Non-Uniform Absorbing Witness -/

/-- Pure-scattering (`σ_a = 0`) `1 × 1` unit-square 2D $S_1$ mesh on `[0, 1] × [0, 1]` with
`σ_T = 1` and `ε = 1`. -/
noncomputable def pureScatteringSnOneMesh :
    Mesh2D (1 * (1 + 1)) 0 0 (snBalanced2D (N := 1) le_rfl) :=
  Mesh2D.uniformSnOne 0 0 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Explicit nonzero spurious mode vector on `pureScatteringSnOneMesh` combining the centered
saddle-point polynomial `(x - 1/2)(y - 1/2)` (`polyXY - (1/2) polyX - (1/2) polyY + (1/4) poly1`)
with balanced boundary-layer modes so all eight midpoint inflow evaluations vanish identically. -/
noncomputable def pureScatteringSnOneSpuriousCoeff : Fin 1 × Fin 1 → Fin 8 → ℝ :=
  let r := Real.exp (-Real.sqrt 3 / 2)
  let γ := (1 / Real.sqrt 3) * (1 / 2 + 2 / Real.sqrt 3)
  fun _ ↦ ![-γ, γ, -γ, -γ, (1 + r) / 4, -(1 + r) / 2, -(1 + r) / 2, 1 + r]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-- Sharpness of `0 < σ_a` at `N = 1`: on `pureScatteringSnOneMesh` (`σ_a = 0`, `σ_T = 1`,
`ε = 1` on `[0, 1] × [0, 1]`), `pureScatteringSnOneSpuriousCoeff` is strictly nonzero yet satisfies
`pureScatteringSnOneMesh.IsGlobalSolution 0`. -/
theorem pureScatteringSnOne_spurious_globalSolution :
    pureScatteringSnOneSpuriousCoeff ≠ 0 ∧
      pureScatteringSnOneMesh.IsGlobalSolution 0 pureScatteringSnOneSpuriousCoeff := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hr_pos : 0 < Real.exp (-Real.sqrt 3 / 2) := Real.exp_pos _
  have hne : pureScatteringSnOneSpuriousCoeff ≠ 0 := by
    intro h0
    have h7 := congrFun (congrFun h0 (0, 0)) 7
    dsimp only [pureScatteringSnOneSpuriousCoeff, Pi.zero_apply] at h7
    rw [vec8_7] at h7
    linarith
  refine ⟨hne, ?_⟩
  let Q1 := snBalanced2D (N := 1) le_rfl
  let C0 : Cell2D := pureScatteringSnOneMesh.cells (0, 0)
  have hC0 : C0.xL = 0 ∧ C0.xR = 1 ∧ C0.yB = 0 ∧ C0.yT = 1 ∧ C0.midX = 1 / 2 ∧ C0.midY = 1 / 2 ∧
      C0.sigmaT = 1 ∧ C0.sigmaA = 0 ∧ C0.eps = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · change ((0 : ℕ) : ℝ) = 0; norm_num
    · change ((0 + 1 : ℕ) : ℝ) = 1; norm_num
    · change ((0 : ℕ) : ℝ) = 0; norm_num
    · change ((0 + 1 : ℕ) : ℝ) = 1; norm_num
    · rw [Cell2D.midX_def]; change (((0 : ℕ) : ℝ) + ((0 + 1 : ℕ) : ℝ)) / 2 = 1 / 2; norm_num
    · rw [Cell2D.midY_def]; change (((0 : ℕ) : ℝ) + ((0 + 1 : ℕ) : ℝ)) / 2 = 1 / 2; norm_num
  rcases hC0 with ⟨hxL, hxR, hyB, hyT, hmidX, hmidY, hsigT, hsigA, heps⟩
  obtain ⟨_, hc_eq, hs_eq⟩ := snBalanced2D_one_eval_quad
  have hif1 : (if -Real.sqrt 3 < 0 then (0 : ℝ) else 1) = 0 := by
    split_ifs with h
    · rfl
    · linarith
  have hif2 : (if Real.sqrt 3 < 0 then (0 : ℝ) else 1) = 1 := by
    split_ifs with h
    · linarith
    · rfl
  have heval_zero : ∀ x y : ℝ, ∀ m : Fin 4,
      ((x = 0 ∧ y = 1 / 2 ∧ (m = 0 ∨ m = 3)) ∨ (x = 1 ∧ y = 1 / 2 ∧ (m = 1 ∨ m = 2)) ∨
       (x = 1 / 2 ∧ y = 0 ∧ (m = 0 ∨ m = 1)) ∨ (x = 1 / 2 ∧ y = 1 ∧ (m = 2 ∨ m = 3))) →
      (snBalanced2D_one_cellBasis C0).eval
        (pureScatteringSnOneSpuriousCoeff (0, 0)) x y m = 0 := by
    intro x y m hcase
    rw [CellBasis2D.eval_apply, Fin.sum_univ_eight, snBalanced2D_one_modes_of_zero hsigA]
    simp only [pureScatteringSnOneSpuriousCoeff, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4,
      vec8_5, vec8_6, vec8_7, hsigT, mul_one, Mode2D.eval_expX, Mode2D.eval_expY,
      Mode2D.eval_poly1, Mode2D.eval_polyX, Mode2D.eval_polyY, Mode2D.eval_polyXY, hxL, hxR,
      hyB, hyT, heps, div_one, hif1, hif2, hc_eq, hs_eq]
    have hexp : Real.exp (-Real.sqrt 3 * (1 / 2 - 0)) = Real.exp (-Real.sqrt 3 / 2) := by
      congr 1; ring
    have hexp' : Real.exp (Real.sqrt 3 * (1 / 2 - 1)) = Real.exp (-Real.sqrt 3 / 2) := by
      congr 1; ring
    rcases hcase with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
        ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, sub_self, mul_zero, Real.exp_zero,
        hexp, hexp'] <;>
      (field_simp [hs3]; ring)
  have hm_posC : ∀ r : Fin 2, Q1.posCIdx r = 0 ∨ Q1.posCIdx r = 3 := fun r ↦ by
    have hp := Q1.c_posCIdx_pos r
    rw [hc_eq] at hp
    rcases fin4_cases (Q1.posCIdx r) with h | h | h | h
    · exact Or.inl h
    · rw [h, vec4_1] at hp; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · rw [h, vec4_2] at hp; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · exact Or.inr h
  have hm_negC : ∀ r : Fin 2, Q1.negCIdx r = 1 ∨ Q1.negCIdx r = 2 := fun r ↦ by
    have hn := Q1.c_negCIdx_neg r
    rw [hc_eq] at hn
    rcases fin4_cases (Q1.negCIdx r) with h | h | h | h
    · rw [h, vec4_0] at hn; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, vec4_3] at hn; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
  have hm_posS : ∀ r : Fin 2, Q1.posSIdx r = 0 ∨ Q1.posSIdx r = 1 := fun r ↦ by
    have hp := Q1.s_posSIdx_pos r
    rw [hs_eq] at hp
    rcases fin4_cases (Q1.posSIdx r) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, vec4_2] at hp; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · rw [h, vec4_3] at hp; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
  have hm_negS : ∀ r : Fin 2, Q1.negSIdx r = 2 ∨ Q1.negSIdx r = 3 := fun r ↦ by
    have hn := Q1.s_negSIdx_neg r
    rw [hs_eq] at hn
    rcases fin4_cases (Q1.negSIdx r) with h | h | h | h
    · rw [h, vec4_0] at hn; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · rw [h, vec4_1] at hn; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs3_pos]
    · exact Or.inl h
    · exact Or.inr h
  have hxN0 : pureScatteringSnOneMesh.xNodes 0 = 0 := by change ((0 : ℕ) : ℝ) = 0; norm_num
  have hxN1 : pureScatteringSnOneMesh.xNodes (Fin.last 1) = 1 := by
    change ((1 : ℕ) : ℝ) = 1; norm_num
  have hyN0 : pureScatteringSnOneMesh.yNodes 0 = 0 := by change ((0 : ℕ) : ℝ) = 0; norm_num
  have hyN1 : pureScatteringSnOneMesh.yNodes (Fin.last 1) = 1 := by
    change ((1 : ℕ) : ℝ) = 1; norm_num
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ Fin.elim0 i,
    fun _ j ↦ Fin.elim0 j⟩
  · obtain rfl : j = 0 := Fin.ext (by omega)
    rw [zero_psiL, hxN0]
    ext r
    change (posCMatrixAt Q1 (snBalanced2D_one_cellBasis C0) 0 C0.midY *ᵥ
      pureScatteringSnOneSpuriousCoeff (0, 0)) r = 0
    rw [posCMatrixAt_mulVec_apply, hmidY]
    exact heval_zero 0 (1 / 2) (Q1.posCIdx r) (Or.inl ⟨rfl, rfl, hm_posC r⟩)
  · obtain rfl : j = 0 := Fin.ext (by omega)
    rw [zero_psiR, hxN1]
    ext r
    change (negCMatrixAt Q1 (snBalanced2D_one_cellBasis C0) 1 C0.midY *ᵥ
      pureScatteringSnOneSpuriousCoeff (0, 0)) r = 0
    rw [negCMatrixAt_mulVec_apply, hmidY]
    exact heval_zero 1 (1 / 2) (Q1.negCIdx r) (Or.inr (Or.inl ⟨rfl, rfl, hm_negC r⟩))
  · obtain rfl : i = 0 := Fin.ext (by omega)
    rw [zero_psiB, hyN0]
    ext r
    change (posSMatrixAt Q1 (snBalanced2D_one_cellBasis C0) C0.midX 0 *ᵥ
      pureScatteringSnOneSpuriousCoeff (0, 0)) r = 0
    rw [posSMatrixAt_mulVec_apply, hmidX]
    exact heval_zero (1 / 2) 0 (Q1.posSIdx r) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hm_posS r⟩)))
  · obtain rfl : i = 0 := Fin.ext (by omega)
    rw [zero_psiT, hyN1]
    ext r
    change (negSMatrixAt Q1 (snBalanced2D_one_cellBasis C0) C0.midX 1 *ᵥ
      pureScatteringSnOneSpuriousCoeff (0, 0)) r = 0
    rw [negSMatrixAt_mulVec_apply, hmidX]
    exact heval_zero (1 / 2) 1 (Q1.negSIdx r)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hm_negS r⟩)))

/-- At `σ_a = 0, N = 1`, the global 2D TFPM system on `[0, 1] × [0, 1]` fails to have trivial
homogeneous kernel, showing that `0 < σ_a` cannot be weakened to `0 ≤ σ_a` in
`Mesh2D.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne`. -/
theorem not_trivial_kernel_pureScatteringSnOneMesh :
    ¬ (∀ α, pureScatteringSnOneMesh.IsGlobalSolution 0 α → α = 0) := by
  intro hall
  obtain ⟨hne, hsol⟩ := pureScatteringSnOne_spurious_globalSolution
  exact hne (hall pureScatteringSnOneSpuriousCoeff hsol)

/-- Concrete non-vacuity witness on a non-uniform `4 × 4` absorbing 2D $S_1$ mesh with quadratically
graded grid coordinates `(i + i^2 / 4)` and heterogeneous multiscale parameters `(ε = 1` vs
`ε = 1 / 100)`, simultaneously inhabiting `Mesh2D.mkSnOne`, `Mesh2D.IsAbsorbingSnOne`, global unique
solvability, and two-layer annular Case II exterior unique solvability. -/
theorem nonuniformAbsorbing4x4_wellPosed :
    let nodes : Fin 5 → ℝ := fun i ↦ (i.val : ℝ) + (i.val : ℝ) ^ 2 / 4
    have hmono : StrictMono nodes := fun i j hij ↦ by
      have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [nodes]; nlinarith
    let G := Mesh2D.mkSnOne nodes hmono nodes hmono
      (fun p ↦ 1 + (p.1.val : ℝ) / 2)
      (fun p ↦ 1 / 2 + (p.2.val : ℝ) / 4)
      (fun p ↦ if p.1.val = 1 then 1 / 100 else 1)
      (fun p ↦ by positivity)
      (fun p ↦ by positivity)
      (fun p ↦ by split_ifs <;> norm_num)
    let D := annularDecomp2D (K := 2) (by decide)
    G.IsAbsorbingSnOne ∧
      (∀ bdy, ∃! α, G.IsGlobalSolution bdy α) ∧
      (∀ bB g₀, ∃! β, D.IsExteriorSolution G (by decide) bB g₀ β) := by
  intro nodes hmono G D
  have hG : G.IsAbsorbingSnOne :=
    Mesh2D.mkSnOne_isAbsorbingSnOne _ _ _ _ _ _ _ _ _ _ fun p ↦ by positivity
  exact ⟨hG, G.existsUnique_isGlobalSolution_of_isAbsorbingSnOne hG,
    D.existsUnique_exteriorSolution_of_isAbsorbingSnOne (by decide) hG⟩

end Papers.arxiv_2401_03147
