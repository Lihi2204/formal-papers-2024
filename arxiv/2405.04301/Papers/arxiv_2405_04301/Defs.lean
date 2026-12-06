module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.PlanarHorospherical

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotropic Horospherical $p$-Minkowski ODEs, Bootstrap, and Bifurcation Thresholds

Core ODE solution predicates on canonical planar horospherical carriers from
`PaperLib.Geometry.Hyperbolic.PlanarHorospherical` (`Hyperboloid.planarHoroCurvOp`,
`Hyperboloid.planarHoroRadCosh`, `Hyperboloid.IsPlanarHoroSupportFun`), the $C^2 \to C^\infty$
smoothness bootstrap, constant-solution root classification for Equation (1.2) and Theorem 1.3,
and the bifurcation thresholds $\gamma_0$, $\gamma_p$, $\gamma_{p,l}$, and $\gamma_{p,q,l}$
(Equation (1.5) and Remark 1.5) for `arXiv:2405.04301v1` under standard Lean axioms.

## Main declarations

* `IsHoroMinkowskiSol`, `IsWeightedHoroMinkowskiSol`,
  `IsWeightedHoroMinkowskiSol.isPlanarHoroSupportFun`,
  `IsHoroMinkowskiSol.isPlanarHoroSupportFun`,
  `contDiff_top_of_c2_weightedHoroMinkowski_ode`, `isWeightedHoroMinkowskiSol_iff_c2`: smooth
  periodic solution predicates, admissibility as planar horospherical support functions, and
  $C^2 \leftrightarrow C^\infty$ bootstrap.
* `gammaZero`, `weightedConstLHS`, `exists_two_pos_roots_const_ode_of_one_lt_of_lt_gammaZero`,
  `existsUnique_pos_root_const_ode_of_one_lt_of_eq_gammaZero`,
  `not_exists_pos_root_const_ode_of_one_lt_of_gammaZero_lt`,
  `existsUnique_pos_root_const_ode_one_of_lt_half`,
  `not_exists_pos_root_const_ode_one_of_half_le`, `existsUnique_pos_root_const_ode_of_lt_one`,
  `existsUnique_pos_root_weighted_const_ode`: constant-solution classification.
* `gammaThresholdP`, `gammaThresholdPL`, `psiEq15`, `remark_1_5`, `uThresholdPQL`,
  `gammaThresholdPQL`, `gammaThresholdPQL_one_eq_gammaThresholdPL`: bifurcation thresholds and
  Remark 1.5 well-definedness.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — Eqs. (1.1), (1.2), (1.4),
  (1.5), Theorem 1.1 constant-solution root counts, Theorem 1.2 thresholds, Theorem 1.4 threshold,
  and Remark 1.5 (lines 327–329).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Hyperboloid Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2405_04301

/-! ### Part 1: ODE Solution Predicates and $C^2 \leftrightarrow C^\infty$ Bootstrap -/

/-- Smooth $2\pi$-periodic positive solution of
$\varphi^{-p} \mathrm{planarHoroCurvOp}(\varphi) = \gamma$. -/
def IsHoroMinkowskiSol (p γ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧ (∀ θ, 0 < φ θ) ∧
    ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ

theorem isHoroMinkowskiSol_def (p γ : ℝ) (φ : ℝ → ℝ) :
    IsHoroMinkowskiSol p γ φ ↔ ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧ ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ := Iff.rfl

@[simp, grind =] theorem isHoroMinkowskiSol_iff {p γ : ℝ} {φ : ℝ → ℝ} :
    IsHoroMinkowskiSol p γ φ ↔ ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧ ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ := Iff.rfl

/-- Smooth $2\pi$-periodic positive solution of the $q$-weighted horospherical $p$-Minkowski ODE
$\varphi^{-p} (\cosh r)^{q-1} A[\varphi] = \gamma$. -/
def IsWeightedHoroMinkowskiSol (p q γ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧ (∀ θ, 0 < φ θ) ∧
    ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ

theorem isWeightedHoroMinkowskiSol_def (p q γ : ℝ) (φ : ℝ → ℝ) :
    IsWeightedHoroMinkowskiSol p q γ φ ↔ ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧
      ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ := Iff.rfl

@[simp, grind =] theorem isWeightedHoroMinkowskiSol_iff {p q γ : ℝ} {φ : ℝ → ℝ} :
    IsWeightedHoroMinkowskiSol p q γ φ ↔ ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧
      ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ := Iff.rfl

/-- At $q = 1$, `IsWeightedHoroMinkowskiSol` coincides with `IsHoroMinkowskiSol`. -/
@[grind =] theorem isWeightedHoroMinkowskiSol_one_iff {p γ : ℝ} {φ : ℝ → ℝ} :
    IsWeightedHoroMinkowskiSol p 1 γ φ ↔ IsHoroMinkowskiSol p γ φ := by
  simp [IsWeightedHoroMinkowskiSol, IsHoroMinkowskiSol]

/-- Whenever $\varphi(\theta) > 0$, the hyperbolic radial cosine satisfies
$1 \le \mathrm{planarHoroRadCosh}(\varphi)(\theta)$. -/
theorem one_le_planarHoroRadCosh_of_pos {φ : ℝ → ℝ} {θ : ℝ} (h : 0 < φ θ) :
    1 ≤ planarHoroRadCosh φ θ := by
  rw [planarHoroRadCosh_def]
  have h1 : 1 ≤ (φ θ + (φ θ)⁻¹) / 2 := by
    rw [le_div_iff₀ zero_lt_two]; nlinarith [sq_nonneg (φ θ - 1), mul_inv_cancel₀ h.ne']
  linarith [div_nonneg (sq_nonneg (deriv φ θ)) (by positivity : 0 ≤ 2 * φ θ)]

/-- Whenever $\varphi(\theta) > 0$, $\mathrm{planarHoroRadCosh}(\varphi)(\theta)$ is
strictly positive. -/
theorem planarHoroRadCosh_pos {φ : ℝ → ℝ} {θ : ℝ} (h : 0 < φ θ) : 0 < planarHoroRadCosh φ θ :=
  zero_lt_one.trans_le (one_le_planarHoroRadCosh_of_pos h)

/-- Every weighted solution with $\gamma > 0$ satisfies
$\mathrm{planarHoroCurvOp}(\varphi)(\theta) > 0$. -/
theorem IsWeightedHoroMinkowskiSol.planarHoroCurvOp_pos {p q γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) (hγ : 0 < γ) (θ : ℝ) :
    0 < planarHoroCurvOp φ θ := by
  obtain ⟨_, _, hpos, hode⟩ := hsol
  have hfac : 0 < (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) :=
    mul_pos (Real.rpow_pos_of_pos (hpos θ) _)
      (Real.rpow_pos_of_pos (planarHoroRadCosh_pos (hpos θ)) _)
  by_contra! hle; linarith [hode θ, mul_nonpos_of_nonneg_of_nonpos hfac.le hle]

/-- Every unweighted solution with $\gamma > 0$ satisfies
$\mathrm{planarHoroCurvOp}(\varphi)(\theta) > 0$. -/
theorem IsHoroMinkowskiSol.planarHoroCurvOp_pos {p γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsHoroMinkowskiSol p γ φ) (hγ : 0 < γ) (θ : ℝ) : 0 < planarHoroCurvOp φ θ :=
  (isWeightedHoroMinkowskiSol_one_iff.mpr hsol).planarHoroCurvOp_pos hγ θ

/-- Every weighted horospherical $p$-Minkowski solution with $\gamma > 0$ is an admissible planar
horospherical support function (`Hyperboloid.IsPlanarHoroSupportFun`). -/
theorem IsWeightedHoroMinkowskiSol.isPlanarHoroSupportFun {p q γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) (hγ : 0 < γ) : IsPlanarHoroSupportFun φ :=
  isPlanarHoroSupportFun_iff.mpr
    ⟨hsol.1.of_le (by simp), hsol.2.1, hsol.2.2.1, hsol.planarHoroCurvOp_pos hγ⟩

/-- Every unweighted horospherical $p$-Minkowski solution with $\gamma > 0$ is an admissible planar
horospherical support function (`Hyperboloid.IsPlanarHoroSupportFun`). -/
theorem IsHoroMinkowskiSol.isPlanarHoroSupportFun {p γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsHoroMinkowskiSol p γ φ) (hγ : 0 < γ) : IsPlanarHoroSupportFun φ :=
  (isWeightedHoroMinkowskiSol_one_iff.mpr hsol).isPlanarHoroSupportFun hγ

/-- Every weighted horospherical $p$-Minkowski solution is differentiable on $\mathbb{R}$. -/
theorem IsWeightedHoroMinkowskiSol.differentiable {p q γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) : Differentiable ℝ φ :=
  hsol.1.differentiable (by simp)

/-- First derivative of a weighted horospherical $p$-Minkowski solution is differentiable. -/
theorem IsWeightedHoroMinkowskiSol.differentiable_deriv {p q γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) : Differentiable ℝ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp hsol.1).2.differentiable (by simp)

/-- Every horospherical $p$-Minkowski solution is differentiable on $\mathbb{R}$. -/
theorem IsHoroMinkowskiSol.differentiable {p γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsHoroMinkowskiSol p γ φ) : Differentiable ℝ φ :=
  hsol.1.differentiable (by simp)

/-- First derivative of a horospherical $p$-Minkowski solution is differentiable. -/
theorem IsHoroMinkowskiSol.differentiable_deriv {p γ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsHoroMinkowskiSol p γ φ) : Differentiable ℝ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp hsol.1).2.differentiable (by simp)

/-- **$C^2 \to C^\infty$ smoothness bootstrap** for the weighted horospherical $p$-Minkowski ODE. -/
theorem contDiff_top_of_c2_weightedHoroMinkowski_ode {p q γ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hpos : ∀ θ, 0 < φ θ)
    (hode : ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ) :
    ContDiff ℝ ∞ φ := by
  have hd2 : ∀ θ, deriv (deriv φ) θ = γ * (φ θ) ^ p * (planarHoroRadCosh φ θ) ^ (1 - q) +
      (deriv φ θ) ^ 2 / (2 * φ θ) - (φ θ - (φ θ)⁻¹) / 2 := fun θ ↦ by
    have hp_pos : 0 < (φ θ) ^ (-p) := Real.rpow_pos_of_pos (hpos θ) _
    have hw_pos : 0 < (planarHoroRadCosh φ θ) ^ (q - 1) :=
      Real.rpow_pos_of_pos (planarHoroRadCosh_pos (hpos θ)) _
    have hcurv : planarHoroCurvOp φ θ = γ * (φ θ) ^ p * (planarHoroRadCosh φ θ) ^ (1 - q) := by
      apply mul_left_cancel₀ (mul_pos hp_pos hw_pos).ne'
      calc (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ := hode θ
        _ = γ * ((φ θ) ^ (-p) * (φ θ) ^ p) *
              ((planarHoroRadCosh φ θ) ^ (q - 1) * (planarHoroRadCosh φ θ) ^ (1 - q)) := by
            rw [← Real.rpow_add (hpos θ), ← Real.rpow_add (planarHoroRadCosh_pos (hpos θ)),
              neg_add_cancel, sub_add_sub_cancel, sub_self, Real.rpow_zero, Real.rpow_zero,
              mul_one, mul_one]
        _ = (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) *
              (γ * (φ θ) ^ p * (planarHoroRadCosh φ θ) ^ (1 - q)) := by ring
    rw [planarHoroCurvOp_def] at hcurv; linarith
  have hboot : ∀ k : ℕ, ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) φ := fun k ↦ by
    induction k with
    | zero => simpa using hφ
    | succ k ih =>
      have hk1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) φ := ih.of_le (by norm_cast; omega)
      have hd_ih : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (deriv φ) := by
        have hsucc := ih
        rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast] at hsucc
        exact (contDiff_succ_iff_deriv.mp hsucc).2.2
      have hφ_ne : ∀ θ, φ θ ≠ 0 := fun θ ↦ (hpos θ).ne'
      have htwoφ_ne : ∀ θ, 2 * φ θ ≠ 0 := fun θ ↦ mul_ne_zero two_ne_zero (hpos θ).ne'
      have hw_cd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (planarHoroRadCosh φ) := by
        rw [funext (planarHoroRadCosh_def φ)]
        exact ((hd_ih.pow 2).div (contDiff_const.mul hk1) htwoφ_ne).add
          ((hk1.add (hk1.inv hφ_ne)).div_const 2)
      have hd2_cd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (deriv (deriv φ)) := by
        rw [funext hd2]
        exact (((contDiff_const.mul (hk1.rpow_const_of_ne hφ_ne)).mul
          (hw_cd.rpow_const_of_ne fun θ ↦ (planarHoroRadCosh_pos (hpos θ)).ne')).add
          ((hd_ih.pow 2).div (contDiff_const.mul hk1) htwoφ_ne)).sub
          ((hk1.sub (hk1.inv hφ_ne)).div_const 2)
      have hd_next : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) (deriv φ) := by
        rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        have hd_diff : Differentiable ℝ (deriv φ) := hd_ih.differentiable (by norm_cast)
        exact ⟨hd_diff, by simp, hd2_cd⟩
      rw [show ((k + 1 + 2 : ℕ) : ℕ∞ω) = ((k + 2 : ℕ) : ℕ∞ω) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      have hk_diff : Differentiable ℝ φ := hk1.differentiable (by norm_cast)
      exact ⟨hk_diff, by simp, hd_next⟩
  exact contDiff_infty.mpr fun n ↦ (hboot n).of_le (by norm_cast; omega)

/-- **$C^2 \to C^\infty$ smoothness bootstrap** for the unweighted horospherical
$p$-Minkowski ODE. -/
theorem contDiff_top_of_c2_horoMinkowski_ode {p γ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hpos : ∀ θ, 0 < φ θ)
    (hode : ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ) : ContDiff ℝ ∞ φ :=
  contDiff_top_of_c2_weightedHoroMinkowski_ode (q := 1) hφ hpos fun θ ↦ by simpa using hode θ

/-- Equivalence between $C^\infty$ and $C^2$ formulations of `IsWeightedHoroMinkowskiSol`. -/
theorem isWeightedHoroMinkowskiSol_iff_c2 {p q γ : ℝ} {φ : ℝ → ℝ} :
    IsWeightedHoroMinkowskiSol p q γ φ ↔
      ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧ (∀ θ, 0 < φ θ) ∧
        ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ :=
  ⟨fun ⟨hcd, hper, hpos, hode⟩ ↦ ⟨hcd.of_le (by simp), hper, hpos, hode⟩,
   fun ⟨hc2, hper, hpos, hode⟩ ↦
     ⟨contDiff_top_of_c2_weightedHoroMinkowski_ode hc2 hpos hode, hper, hpos, hode⟩⟩

/-- Equivalence between $C^\infty$ and $C^2$ formulations of `IsHoroMinkowskiSol`. -/
theorem isHoroMinkowskiSol_iff_c2 {p γ : ℝ} {φ : ℝ → ℝ} :
    IsHoroMinkowskiSol p γ φ ↔
      ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧ (∀ θ, 0 < φ θ) ∧
        ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ := by
  rw [← isWeightedHoroMinkowskiSol_one_iff, isWeightedHoroMinkowskiSol_iff_c2]; simp

/-! ### Part 2: Constant Solutions, Bifurcation Thresholds, and Remark 1.5 -/

/-- Constant $\varphi \equiv c$ ($c > 0$) solves `IsWeightedHoroMinkowskiSol` iff
$c^{-p} ((c + c^{-1})/2)^{q - 1} ((c - c^{-1})/2) = \gamma$. -/
theorem isWeightedHoroMinkowskiSol_const_iff {p q γ c : ℝ} (hc : 0 < c) :
    IsWeightedHoroMinkowskiSol p q γ (fun _ ↦ c) ↔
      c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ := by
  have hw : ∀ θ, planarHoroRadCosh (fun _ ↦ c) θ = (c + c⁻¹) / 2 := fun _ ↦ by
    rw [planarHoroRadCosh_def]; simp
  have hc_op : ∀ θ, planarHoroCurvOp (fun _ ↦ c) θ = (c - c⁻¹) / 2 := fun _ ↦ by
    rw [planarHoroCurvOp_def]; simp
  refine ⟨fun ⟨_, _, _, hode⟩ ↦ ?_, fun heq ↦ ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ hc, fun θ ↦ ?_⟩⟩
  · have h0 := hode 0; rwa [hw 0, hc_op 0] at h0
  · rwa [hw θ, hc_op θ]

/-- Constant $\varphi \equiv c$ ($c > 0$) solves `IsHoroMinkowskiSol` iff
$c^{1 - p} - c^{-1 - p} = 2\gamma$. -/
theorem isHoroMinkowskiSol_const_iff {p γ c : ℝ} (hc : 0 < c) :
    IsHoroMinkowskiSol p γ (fun _ ↦ c) ↔ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ := by
  rw [← isWeightedHoroMinkowskiSol_one_iff, isWeightedHoroMinkowskiSol_const_iff hc,
    sub_self, Real.rpow_zero, mul_one]
  have h1 : c ^ (-p) * c = c ^ (1 - p) := by rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have h2 : c ^ (-p) * c⁻¹ = c ^ (-1 - p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc]; congr 1; ring
  constructor <;> intro h <;> linarith

/-- Any positive root $c > 0$ of the weighted constant-solution equation with $\gamma > 0$ has
$1 < c$. -/
theorem one_lt_of_weighted_const_ode {p q γ c : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (heq : c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ) : 1 < c := by
  have hpos1 : 0 < c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (by positivity) _)
  have hdiff : 0 < (c - c⁻¹) / 2 := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hpos1.le hle]
  have hmul : 0 < c * (c - c⁻¹) := mul_pos hc (by linarith)
  rw [mul_sub, mul_inv_cancel₀ hc.ne'] at hmul; nlinarith

/-- Any positive root $c > 0$ of $c^{1 - p} - c^{-1 - p} = 2\gamma$ with $\gamma > 0$
satisfies $1 < c$. -/
theorem one_lt_of_const_ode {p γ c : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (heq : c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) : 1 < c := by
  have hsol := (isHoroMinkowskiSol_const_iff hc).mpr heq
  rw [← isWeightedHoroMinkowskiSol_one_iff, isWeightedHoroMinkowskiSol_const_iff hc] at hsol
  exact one_lt_of_weighted_const_ode hc hγ hsol

/-- Critical constant-solution threshold
$\gamma_0(p) = (p - 1)^{(p - 1)/2} / (p + 1)^{(p + 1)/2}$ for $p > 1$. -/
noncomputable def gammaZero (p : ℝ) : ℝ := (p - 1) ^ ((p - 1) / 2) / (p + 1) ^ ((p + 1) / 2)

theorem gammaZero_def (p : ℝ) :
    gammaZero p = (p - 1) ^ ((p - 1) / 2) / (p + 1) ^ ((p + 1) / 2) := rfl

/-- For $p > 1$, $\gamma_0(p) > 0$. -/
theorem gammaZero_pos {p : ℝ} (hp : 1 < p) : 0 < gammaZero p :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

private noncomputable def constOdeLHS (p c : ℝ) : ℝ := c ^ (1 - p) - c ^ (-1 - p)

private lemma hasDerivAt_constOdeLHS {p c : ℝ} (hc : 0 < c) :
    HasDerivAt (constOdeLHS p) (c ^ (-2 - p) * ((1 - p) * c ^ 2 + (1 + p))) c := by
  change HasDerivAt (fun x : ℝ ↦ x ^ (1 - p) - x ^ (-1 - p)) _ c
  have hd1 := (hasDerivAt_id c).rpow_const (p := 1 - p) (Or.inl hc.ne')
  have hd2 := (hasDerivAt_id c).rpow_const (p := -1 - p) (Or.inl hc.ne')
  refine (hd1.sub hd2).congr_deriv ?_
  have hpow : c ^ (-2 - p) * c ^ 2 = c ^ (-p) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]; congr 1; push_cast; ring
  simp only [id_eq, one_mul, show 1 - p - 1 = -p by ring, show -1 - p - 1 = -2 - p by ring]
  linear_combination (1 - p) * hpow.symm

private lemma continuousOn_constOdeLHS_Ioi (p : ℝ) : ContinuousOn (constOdeLHS p) (Ioi 0) :=
  fun _ hc ↦ (hasDerivAt_constOdeLHS hc).continuousAt.continuousWithinAt

private lemma constOdeLHS_at_sqrt_eq_two_gammaZero {p : ℝ} (hp : 1 < p) :
    constOdeLHS p (Real.sqrt ((p + 1) / (p - 1))) = 2 * gammaZero p := by
  set q := (p + 1) / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p + 1 := by linarith
  have hq_pos : 0 < q := div_pos hp2 hp1
  set c₀ := Real.sqrt q
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hq_pos
  have hc₀_sq : c₀ ^ (-2 : ℝ) = (p - 1) / (p + 1) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hc₀_pos.le, Real.rpow_natCast,
      Real.sq_sqrt hq_pos.le, inv_div]
  have hc₀_pow : c₀ ^ (1 - p) = (p - 1) ^ ((p - 1) / 2) / (p + 1) ^ ((p - 1) / 2) := by
    rw [show c₀ = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q, ← Real.rpow_mul hq_pos.le,
      show (1 / 2 : ℝ) * (1 - p) = -((p - 1) / 2) by ring, Real.rpow_neg hq_pos.le,
      ← Real.inv_rpow hq_pos.le, inv_div, Real.div_rpow hp1.le hp2.le]
  have hfac : constOdeLHS p c₀ = c₀ ^ (1 - p) * (1 - c₀ ^ (-2 : ℝ)) := by
    dsimp [constOdeLHS]; rw [mul_sub, mul_one, ← Real.rpow_add hc₀_pos]; congr 2; ring
  rw [hfac, hc₀_pow, hc₀_sq, show 1 - (p - 1) / (p + 1) = 2 / (p + 1) by field_simp [hp2.ne']; ring,
    gammaZero_def]
  have hp_split : (p + 1) ^ ((p + 1) / 2) = (p + 1) ^ ((p - 1) / 2) * (p + 1) := by
    rw [← Real.rpow_add_one hp2.ne']; congr 1; ring
  rw [hp_split]; field_simp [hp2.ne', (Real.rpow_pos_of_pos hp2 ((p - 1) / 2)).ne']

private lemma strictMonoOn_constOdeLHS_Icc {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (constOdeLHS p) (Icc 1 (Real.sqrt ((p + 1) / (p - 1)))) := by
  have hp1 : 0 < p - 1 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 _)
    ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ zero_lt_one.trans_le hx.1) fun c hc ↦ ?_
  rw [interior_Icc] at hc
  have hc_pos : 0 < c := zero_lt_one.trans hc.1
  rw [(hasDerivAt_constOdeLHS hc_pos).deriv]
  have hcsq : c ^ 2 < (p + 1) / (p - 1) := by
    have hlt := pow_lt_pow_left₀ hc.2 hc_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_pos (by linarith) hp1).le] at hlt
  exact mul_pos (Real.rpow_pos_of_pos hc_pos _) (by have := (lt_div_iff₀ hp1).mp hcsq; nlinarith)

private lemma strictAntiOn_constOdeLHS_Ici {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (constOdeLHS p) (Ici (Real.sqrt ((p + 1) / (p - 1)))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < (p + 1) / (p - 1) := div_pos (by linarith) hp1
  have hc₀_pos : 0 < Real.sqrt ((p + 1) / (p - 1)) := Real.sqrt_pos.mpr hq_pos
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ hc₀_pos.trans_le hx) fun c hc ↦ ?_
  rw [interior_Ici] at hc
  have hc_pos : 0 < c := hc₀_pos.trans hc
  rw [(hasDerivAt_constOdeLHS hc_pos).deriv]
  have hcsq : (p + 1) / (p - 1) < c ^ 2 := by
    have hlt := pow_lt_pow_left₀ hc hc₀_pos.le two_ne_zero
    rwa [Real.sq_sqrt hq_pos.le] at hlt
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hc_pos _)
    (by have := (div_lt_iff₀ hp1).mp hcsq; nlinarith)

private lemma tendsto_constOdeLHS_atTop_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (constOdeLHS p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun c : ℝ ↦ c ^ (1 - p)) atTop (𝓝 0) := by
    rw [show 1 - p = -(p - 1) by ring]; exact tendsto_rpow_neg_atTop (by linarith)
  have h2 : Tendsto (fun c : ℝ ↦ c ^ (-1 - p)) atTop (𝓝 0) := by
    rw [show -1 - p = -(p + 1) by ring]; exact tendsto_rpow_neg_atTop (by linarith)
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub

/-- For $p > 1$ and $0 < \gamma < \gamma_0(p)$, $c^{1 - p} - c^{-1 - p} = 2\gamma$ has
exactly two positive roots $0 < c_1 < c_2$. -/
theorem exists_two_pos_roots_const_ode_of_one_lt_of_lt_gammaZero {p γ : ℝ}
    (hp : 1 < p) (hγ_pos : 0 < γ) (hγ_lt : γ < gammaZero p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      c₁ ^ (1 - p) - c₁ ^ (-1 - p) = 2 * γ ∧
      c₂ ^ (1 - p) - c₂ ^ (-1 - p) = 2 * γ ∧
      ∀ c > 0, c ^ (1 - p) - c ^ (-1 - p) = 2 * γ ↔ c = c₁ ∨ c = c₂ := by
  set c₀ := Real.sqrt ((p + 1) / (p - 1))
  have hp1 : 0 < p - 1 := by linarith
  have hc₀_gt1 : 1 < c₀ := by rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hp1]; linarith
  have hf1 : constOdeLHS p 1 = 0 := by simp [constOdeLHS]
  have hfc₀ : constOdeLHS p c₀ = 2 * gammaZero p := constOdeLHS_at_sqrt_eq_two_gammaZero hp
  have hmem₁ : 2 * γ ∈ Icc (constOdeLHS p 1) (constOdeLHS p c₀) := ⟨by linarith, by linarith⟩
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Icc hc₀_gt1.le
    ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ zero_lt_one.trans_le hx.1) hmem₁
  have hc₁_gt1 : 1 < c₁ := lt_of_le_of_ne hc₁_mem.1 fun h ↦ by linarith [h ▸ hf1]
  have hc₁_ltc₀ : c₁ < c₀ := lt_of_le_of_ne hc₁_mem.2 fun h ↦ by linarith [h ▸ hfc₀]
  have hev : ∀ᶠ C in atTop, constOdeLHS p C < 2 * γ :=
    (tendsto_constOdeLHS_atTop_zero hp).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨C, hC_lt, hC_ge⟩ := (hev.and (Ici_mem_atTop (c₀ + 1))).exists
  have hc₀_lt_C : c₀ < C := by linarith [mem_Ici.mp hC_ge]
  have hmem₂ : 2 * γ ∈ Icc (constOdeLHS p C) (constOdeLHS p c₀) := ⟨hC_lt.le, by linarith⟩
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := intermediate_value_Icc' hc₀_lt_C.le
    ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ (zero_lt_one.trans hc₀_gt1).trans_le hx.1)
    hmem₂
  have hc₀_lt_c₂ : c₀ < c₂ := lt_of_le_of_ne hc₂_mem.1 fun h ↦ by linarith [h ▸ hfc₀]
  refine ⟨c₁, c₂, zero_lt_one.trans hc₁_gt1, hc₁_ltc₀.trans hc₀_lt_c₂, hc₁_eq, hc₂_eq,
    fun c hc ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hc_gt1 : 1 < c := one_lt_of_const_ode hc hγ_pos heq
    change constOdeLHS p c = 2 * γ at heq
    rcases le_or_gt c c₀ with hle | hgt
    · exact Or.inl ((strictMonoOn_constOdeLHS_Icc hp).injOn ⟨hc_gt1.le, hle⟩ hc₁_mem
        (heq.trans hc₁_eq.symm))
    · exact Or.inr ((strictAntiOn_constOdeLHS_Ici hp).injOn hgt.le hc₀_lt_c₂.le
        (heq.trans hc₂_eq.symm))
  · rintro (rfl | rfl); exacts [hc₁_eq, hc₂_eq]

/-- For $p > 1$ and $\gamma = \gamma_0(p)$, $c^{1 - p} - c^{-1 - p} = 2\gamma$ has a unique
positive root. -/
theorem existsUnique_pos_root_const_ode_of_one_lt_of_eq_gammaZero {p : ℝ} (hp : 1 < p) :
    ∃! c : ℝ, 0 < c ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * gammaZero p := by
  set c₀ := Real.sqrt ((p + 1) / (p - 1))
  have hp1 : 0 < p - 1 := by linarith
  have hc₀_gt1 : 1 < c₀ := by rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hp1]; linarith
  have hfc₀ : constOdeLHS p c₀ = 2 * gammaZero p := constOdeLHS_at_sqrt_eq_two_gammaZero hp
  refine ⟨c₀, ⟨zero_lt_one.trans hc₀_gt1, hfc₀⟩, fun c ⟨hc_pos, heq⟩ ↦ ?_⟩
  have hc_gt1 : 1 < c := one_lt_of_const_ode hc_pos (gammaZero_pos hp) heq
  change constOdeLHS p c = 2 * gammaZero p at heq
  rcases lt_trichotomy c c₀ with hlt | rfl | hgt
  · linarith [strictMonoOn_constOdeLHS_Icc hp ⟨hc_gt1.le, hlt.le⟩ ⟨hc₀_gt1.le, le_rfl⟩ hlt]
  · rfl
  · linarith [strictAntiOn_constOdeLHS_Ici hp le_rfl hgt.le hgt]

/-- Explicit evaluation of $c^{1 - p} - c^{-1 - p}$ at $c = \sqrt{(p + 1)/(p - 1)}$ for
$p > 1$. -/
theorem const_ode_at_sqrt_eq_two_gammaZero {p : ℝ} (hp : 1 < p) :
    (Real.sqrt ((p + 1) / (p - 1))) ^ (1 - p) -
      (Real.sqrt ((p + 1) / (p - 1))) ^ (-1 - p) = 2 * gammaZero p :=
  constOdeLHS_at_sqrt_eq_two_gammaZero hp

/-- For $p > 1$ and $\gamma > \gamma_0(p)$, $c^{1 - p} - c^{-1 - p} = 2\gamma$ has no
positive solution. -/
theorem not_exists_pos_root_const_ode_of_one_lt_of_gammaZero_lt {p γ : ℝ}
    (hp : 1 < p) (hγ : gammaZero p < γ) :
    ¬ ∃ c > 0, c ^ (1 - p) - c ^ (-1 - p) = 2 * γ := by
  rintro ⟨c, hc_pos, heq⟩
  set c₀ := Real.sqrt ((p + 1) / (p - 1))
  have hp1 : 0 < p - 1 := by linarith
  have hc₀_gt1 : 1 < c₀ := by rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hp1]; linarith
  have hfc₀ : constOdeLHS p c₀ = 2 * gammaZero p := constOdeLHS_at_sqrt_eq_two_gammaZero hp
  have hc_gt1 : 1 < c := one_lt_of_const_ode hc_pos ((gammaZero_pos hp).trans hγ) heq
  change constOdeLHS p c = 2 * γ at heq
  rcases le_or_gt c c₀ with hle | hgt
  · have hmono := (strictMonoOn_constOdeLHS_Icc hp).monotoneOn
      ⟨hc_gt1.le, hle⟩ ⟨hc₀_gt1.le, le_rfl⟩ hle
    linarith
  · linarith [strictAntiOn_constOdeLHS_Ici hp le_rfl hgt.le hgt]

/-- For $p = 1$ and $0 < \gamma < 1 / 2$, $c^0 - c^{-2} = 2\gamma$ has a unique positive
root. -/
theorem existsUnique_pos_root_const_ode_one_of_lt_half {γ : ℝ}
    (_hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2) :
    ∃! c : ℝ, 0 < c ∧ c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ := by
  have h12γ : 0 < 1 - 2 * γ := by linarith
  set c₀ := (Real.sqrt (1 - 2 * γ))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr h12γ)
  have heval : ∀ c : ℝ, 0 < c → c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 1 - (c ^ 2)⁻¹ :=
    fun c hc ↦ by
      rw [sub_self, Real.rpow_zero, show (-1 - (1 : ℝ)) = -(2 : ℕ) by norm_num,
        Real.rpow_neg hc.le, Real.rpow_natCast]
  refine ⟨c₀, ⟨hc₀_pos, ?_⟩, fun c ⟨hc_pos, heq⟩ ↦ ?_⟩
  · rw [heval c₀ hc₀_pos, inv_pow, inv_inv, Real.sq_sqrt h12γ.le]; ring
  · rw [heval c hc_pos] at heq
    have hcsq : c ^ 2 = (1 - 2 * γ)⁻¹ := by
      have : (c ^ 2)⁻¹ = 1 - 2 * γ := by linarith
      rw [← this, inv_inv]
    have hc_eq : c = Real.sqrt ((1 - 2 * γ)⁻¹) := by rw [← hcsq, Real.sqrt_sq hc_pos.le]
    rwa [Real.sqrt_inv] at hc_eq

/-- For $p = 1$ and $\gamma \ge 1 / 2$, $c^0 - c^{-2} = 2\gamma$ has no positive solution. -/
theorem not_exists_pos_root_const_ode_one_of_half_le {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    ¬ ∃ c > 0, c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ := by
  rintro ⟨c, hc_pos, heq⟩
  rw [sub_self, Real.rpow_zero, show (-1 - (1 : ℝ)) = -(2 : ℕ) by norm_num,
    Real.rpow_neg hc_pos.le, Real.rpow_natCast] at heq
  linarith [show 0 < (c ^ 2)⁻¹ by positivity]

/-- For $p < 1$ and $\gamma > 0$, $c^{1 - p} - c^{-1 - p} = 2\gamma$ has a unique positive
root (satisfying $1 < c$). -/
theorem existsUnique_pos_root_const_ode_of_lt_one {p γ : ℝ} (hp : p < 1) (hγ : 0 < γ) :
    ∃! c : ℝ, 0 < c ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ := by
  have hmono : StrictMonoOn (constOdeLHS p) (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ zero_lt_one.trans_le hx) fun c hc ↦ ?_
    rw [interior_Ici] at hc
    have hc1 : 1 < c := hc
    have hc_pos : 0 < c := zero_lt_one.trans hc1
    rw [(hasDerivAt_constOdeLHS hc_pos).deriv]
    have hcsq1 : 1 < c ^ 2 := by nlinarith
    have hpos_lin : 0 < (1 - p) * c ^ 2 + (1 + p) := by
      have h1 : 1 - p ≤ (1 - p) * c ^ 2 := le_mul_of_one_le_right (by linarith) hcsq1.le
      linarith
    exact mul_pos (Real.rpow_pos_of_pos hc_pos _) hpos_lin
  have hlim : Tendsto (constOdeLHS p) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop (f₁ := fun c : ℝ ↦ (3 / 4 : ℝ) * c ^ (1 - p)) ?_
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - p)).const_mul_atTop (by norm_num))
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with c (hc : 2 ≤ c)
    have hc_pos : 0 < c := by linarith
    have hfac : constOdeLHS p c = c ^ (1 - p) * (1 - (c ^ 2)⁻¹) := by
      dsimp [constOdeLHS]
      rw [mul_sub, mul_one, ← Real.rpow_natCast c 2, ← Real.rpow_neg hc_pos.le,
        ← Real.rpow_add hc_pos]; congr 2; push_cast; ring
    rw [hfac, mul_comm (3 / 4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc_pos.le _)
    have hinv : (c ^ 2)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨C, hC_gt, hC_ge⟩ := ((hlim.eventually (Ioi_mem_atTop (2 * γ))).and
    (Ici_mem_atTop (2 : ℝ))).exists
  have h1C : (1 : ℝ) ≤ C := by linarith [mem_Ici.mp hC_ge]
  have hf1 : constOdeLHS p 1 = 0 := by simp [constOdeLHS]
  have hmem : 2 * γ ∈ Icc (constOdeLHS p 1) (constOdeLHS p C) :=
    ⟨by linarith, (mem_Ioi.mp hC_gt).le⟩
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Icc h1C
    ((continuousOn_constOdeLHS_Ioi p).mono fun _ hx ↦ zero_lt_one.trans_le hx.1) hmem
  refine ⟨c₀, ⟨zero_lt_one.trans_le hc₀_mem.1, hc₀_eq⟩, fun c ⟨hc_pos, heq⟩ ↦ ?_⟩
  exact hmono.injOn (one_lt_of_const_ode hc_pos hγ heq).le hc₀_mem.1 (heq.trans hc₀_eq.symm)

/-- Left-hand side $c^{-p} ((c + c^{-1})/2)^{q-1} ((c - c^{-1})/2)$ of the weighted
constant-solution algebraic equation. -/
noncomputable def weightedConstLHS (p q c : ℝ) : ℝ :=
  c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2)

/-- Unfolding equation for `weightedConstLHS`. -/
theorem weightedConstLHS_def (p q c : ℝ) :
    weightedConstLHS p q c = c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) := rfl

/-- Strict monotonicity of `weightedConstLHS p q` on $[1, \infty)$ for $p \le 0$ and $q \ge 1$. -/
theorem strictMonoOn_weightedConstLHS {p q : ℝ} (hp : p ≤ 0) (hq : 1 ≤ q) :
    StrictMonoOn (weightedConstLHS p q) (Ici 1) := fun a ha b hb hab ↦ by
  have ha1 : 1 ≤ a := ha
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hadd : (a + a⁻¹) / 2 < (b + b⁻¹) / 2 := by
    have hdiff : (b + b⁻¹) / 2 - (a + a⁻¹) / 2 = (b - a) * (a * b - 1) / (2 * a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    have hpos : 0 < (b - a) * (a * b - 1) / (2 * a * b) :=
      div_pos (mul_pos (sub_pos.mpr hab) (by nlinarith)) (by positivity)
    linarith
  have hp_le : a ^ (-p) ≤ b ^ (-p) := Real.rpow_le_rpow ha_pos.le hab.le (by linarith)
  have hw_a : 1 ≤ (a + a⁻¹) / 2 := by
    rw [le_div_iff₀ zero_lt_two]; nlinarith [sq_nonneg (a - 1), mul_inv_cancel₀ ha_pos.ne']
  have hw_le : ((a + a⁻¹) / 2) ^ (q - 1) ≤ ((b + b⁻¹) / 2) ^ (q - 1) :=
    Real.rpow_le_rpow (by linarith) hadd.le (by linarith)
  have hs_nn : 0 ≤ (a - a⁻¹) / 2 := by linarith [inv_le_one_of_one_le₀ ha1]
  have hs_lt : (a - a⁻¹) / 2 < (b - b⁻¹) / 2 := by linarith [inv_strictAnti₀ ha_pos hab]
  have hprod_le : a ^ (-p) * ((a + a⁻¹) / 2) ^ (q - 1) ≤ b ^ (-p) * ((b + b⁻¹) / 2) ^ (q - 1) :=
    mul_le_mul hp_le hw_le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hb_pos.le _)
  have hprod_pos : 0 < b ^ (-p) * ((b + b⁻¹) / 2) ^ (q - 1) :=
    mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  dsimp [weightedConstLHS]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hprod_le hs_nn)
    (mul_lt_mul_of_pos_left hs_lt hprod_pos)

/-- Unique positive root of `weightedConstLHS p q c = γ` for $p \le 0$, $q \ge 1$, $\gamma > 0$. -/
theorem existsUnique_pos_root_weighted_const_ode_of_nonpos {p q γ : ℝ}
    (hp : p ≤ 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    ∃! c : ℝ, 0 < c ∧ weightedConstLHS p q c = γ := by
  have hF_cont : ContinuousOn (weightedConstLHS p q) (Ici 1) := by
    refine ((ContinuousOn.rpow_const continuousOn_id fun c hc ↦
      Or.inl (zero_lt_one.trans_le hc).ne').mul
      (ContinuousOn.rpow_const
        ((continuousOn_id.add (continuousOn_id.inv₀ fun c hc ↦
          (zero_lt_one.trans_le hc).ne')).div_const 2) fun c hc ↦ Or.inl ?_)).mul
      ((continuousOn_id.sub (continuousOn_id.inv₀ fun c hc ↦
        (zero_lt_one.trans_le hc).ne')).div_const 2)
    have hc_pos : 0 < c := zero_lt_one.trans_le hc
    exact (div_pos (add_pos hc_pos (inv_pos.mpr hc_pos)) zero_lt_two).ne'
  set C : ℝ := 2 * γ + 2
  have h1C : (1 : ℝ) ≤ C := by linarith
  have hFC : γ ≤ weightedConstLHS p q C := by
    have hC_pos : 0 < C := by linarith
    have hpC : 1 ≤ C ^ (-p) := Real.one_le_rpow h1C (by linarith)
    have hwC_base : 1 ≤ (C + C⁻¹) / 2 := by
      rw [le_div_iff₀ zero_lt_two]; nlinarith [sq_nonneg (C - 1), mul_inv_cancel₀ hC_pos.ne']
    have hwC : 1 ≤ ((C + C⁻¹) / 2) ^ (q - 1) := Real.one_le_rpow hwC_base (by linarith)
    have hsC : γ ≤ (C - C⁻¹) / 2 := by have := inv_le_one_of_one_le₀ h1C; dsimp [C]; linarith
    have h1 : 1 ≤ C ^ (-p) * ((C + C⁻¹) / 2) ^ (q - 1) := by nlinarith
    dsimp [weightedConstLHS]; nlinarith
  have hF1 : weightedConstLHS p q 1 = 0 := by simp [weightedConstLHS]
  have hmem : γ ∈ Icc (weightedConstLHS p q 1) (weightedConstLHS p q C) := ⟨by linarith, hFC⟩
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ :=
    intermediate_value_Icc h1C (hF_cont.mono Icc_subset_Ici_self) hmem
  refine ⟨c₀, ⟨zero_lt_one.trans_le hc₀_mem.1, hc₀_eq⟩, fun c ⟨hc_pos, heq⟩ ↦ ?_⟩
  exact (strictMonoOn_weightedConstLHS hp hq).injOn
    (one_lt_of_weighted_const_ode hc_pos hγ heq).le hc₀_mem.1 (heq.trans hc₀_eq.symm)

/-- For $p \le -1$, $q \ge 1$, and $\gamma > 0$, the weighted constant-solution equation has a
unique positive solution $c > 0$ (which satisfies $1 < c$). -/
theorem existsUnique_pos_root_weighted_const_ode {p q γ : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) :
    ∃! c : ℝ, 0 < c ∧ c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ :=
  existsUnique_pos_root_weighted_const_ode_of_nonpos (by linarith) hq hγ

/-- First-mode unweighted bifurcation threshold $\gamma_p$ for $p < -7$. -/
noncomputable def gammaThresholdP (p : ℝ) : ℝ :=
  -3 / (1 + p) * ((7 + p) / (1 + p)) ^ ((p - 1) / 2)

theorem gammaThresholdP_def (p : ℝ) :
    gammaThresholdP p = -3 / (1 + p) * ((7 + p) / (1 + p)) ^ ((p - 1) / 2) := rfl

/-- Mode-$(l + 1)$ unweighted bifurcation threshold $\gamma_{p, l}$. -/
noncomputable def gammaThresholdPL (p : ℝ) (l : ℕ) : ℝ :=
  (1 - ((l : ℝ) + 1) ^ 2) / (1 + p) *
    ((2 * ((l : ℝ) + 1) ^ 2 - 1 + p) / (1 + p)) ^ ((p - 1) / 2)

theorem gammaThresholdPL_def (p : ℝ) (l : ℕ) :
    gammaThresholdPL p l = (1 - ((l : ℝ) + 1) ^ 2) / (1 + p) *
      ((2 * ((l : ℝ) + 1) ^ 2 - 1 + p) / (1 + p)) ^ ((p - 1) / 2) := rfl

@[simp, grind =] theorem gammaThresholdPL_one (p : ℝ) :
    gammaThresholdPL p 1 = gammaThresholdP p := by
  rw [gammaThresholdPL_def, gammaThresholdP_def]; norm_num

/-- Auxiliary rational-power function $\psi(p, q, u)$ governing the mode-$(l + 1)$ weighted
bifurcation threshold. -/
noncomputable def psiEq15 (p q u : ℝ) : ℝ :=
  (1 - p) + (1 + p) * u ^ (-4 : ℝ) + (q - 1) * (1 - u ^ (-4 : ℝ)) ^ 2 / (1 + u ^ (-4 : ℝ))

theorem psiEq15_def (p q u : ℝ) :
    psiEq15 p q u = (1 - p) + (1 + p) * u ^ (-4 : ℝ) +
      (q - 1) * (1 - u ^ (-4 : ℝ)) ^ 2 / (1 + u ^ (-4 : ℝ)) := rfl

@[simp, grind =] theorem psiEq15_one_right (p u : ℝ) :
    psiEq15 p 1 u = (1 - p) + (1 + p) * u ^ (-4 : ℝ) := by simp [psiEq15]

/-- For $p < -1$ and $q \ge 1$, `psiEq15 p q` is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_psiEq15 {p q : ℝ} (hp : p < -1) (hq : 1 ≤ q) :
    StrictMonoOn (psiEq15 p q) (Ioi 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans hu₁
  have hu₂_pos : 0 < u₂ := zero_lt_one.trans hu₂
  set t₁ := u₁ ^ (-4 : ℝ); set t₂ := u₂ ^ (-4 : ℝ)
  have ht₂_pos : 0 < t₂ := Real.rpow_pos_of_pos hu₂_pos _
  have ht_lt : t₂ < t₁ := Real.rpow_lt_rpow_of_neg hu₁_pos hlt (by norm_num)
  have ht₁_lt1 : t₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hu₁ (by norm_num)
  have hlin : (1 + p) * t₁ < (1 + p) * t₂ := mul_lt_mul_of_neg_left ht_lt (by linarith)
  have hden : (1 - t₁) ^ 2 / (1 + t₁) ≤ (1 - t₂) ^ 2 / (1 + t₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff : (1 - t₂) ^ 2 * (1 + t₁) - (1 - t₁) ^ 2 * (1 + t₂) =
        (t₁ - t₂) * ((1 - t₁) + (1 - t₂) + (1 - t₁ * t₂)) := by ring
    have hprod_pos : 0 < (t₁ - t₂) * ((1 - t₁) + (1 - t₂) + (1 - t₁ * t₂)) := by
      have ht12 : t₁ * t₂ < 1 := by nlinarith
      exact mul_pos (by linarith) (by linarith)
    linarith
  have hq_term : (q - 1) * (1 - t₁) ^ 2 / (1 + t₁) ≤ (q - 1) * (1 - t₂) ^ 2 / (1 + t₂) := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hden (by linarith)
  rw [psiEq15_def, psiEq15_def]
  change (1 - p) + (1 + p) * t₁ + (q - 1) * (1 - t₁) ^ 2 / (1 + t₁) <
    (1 - p) + (1 + p) * t₂ + (q - 1) * (1 - t₂) ^ 2 / (1 + t₂)
  linarith

private lemma continuousAt_psiEq15 {p q u : ℝ} (hu : 0 < u) :
    ContinuousAt (psiEq15 p q) u := by
  have ht_pos : 0 < 1 + u ^ (-4 : ℝ) := by linarith [Real.rpow_pos_of_pos hu (-4 : ℝ)]
  have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (-4 : ℝ)) u :=
    continuousAt_id.rpow_const (Or.inl hu.ne')
  exact (continuousAt_const.add (continuousAt_const.mul hrpow)).add
    ((continuousAt_const.mul ((continuousAt_const.sub hrpow).pow 2)).div
      (continuousAt_const.add hrpow) ht_pos.ne')

/-- As $u \to 1^+$, $\psi(p, q, u) \to 2$. -/
theorem tendsto_psiEq15_nhdsGT_one (p q : ℝ) :
    Tendsto (psiEq15 p q) (𝓝[>] 1) (𝓝 2) := by
  have hval : psiEq15 p q 1 = 2 := by simp [psiEq15]; ring
  rw [← hval]; exact (continuousAt_psiEq15 zero_lt_one).tendsto.mono_left nhdsWithin_le_nhds

/-- As $u \to +\infty$, $\psi(p, q, u) \to q - p$. -/
theorem tendsto_psiEq15_atTop (p q : ℝ) :
    Tendsto (psiEq15 p q) atTop (𝓝 (q - p)) := by
  have ht : Tendsto (fun u : ℝ ↦ u ^ (-4 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)
  have hlim : Tendsto (psiEq15 p q) atTop
      (𝓝 ((1 - p) + (1 + p) * 0 + (q - 1) * (1 - 0) ^ 2 / (1 + 0))) :=
    ((tendsto_const_nhds.add (ht.const_mul (1 + p))).add
      (((tendsto_const_nhds.sub ht).pow 2 |>.const_mul (q - 1)).div
        (tendsto_const_nhds.add ht) (by norm_num)))
  rwa [show (1 - p) + (1 + p) * 0 + (q - 1) * (1 - 0) ^ 2 / (1 + 0) = q - p by ring] at hlim

/-- Unique solvability of $\psi(p, q, u) = 2(l + 1)^2$ on $(1, \infty)$ when $p < -1$,
$q \ge 1$, $l \ge 1$, and $q - p > 2(l + 1)^2$. -/
theorem existsUnique_psiEq15_eq {p q : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p) :
    ∃! u : ℝ, 1 < u ∧ psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2 := by
  have hl_real : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have htarget_gt2 : 2 < 2 * ((l : ℝ) + 1) ^ 2 := by nlinarith
  have hcont : ContinuousOn (psiEq15 p q) (Ioi 1) :=
    fun _ hu ↦ (continuousAt_psiEq15 (zero_lt_one.trans hu)).continuousWithinAt
  obtain ⟨a, ha_lt, ha_gt1⟩ := ((tendsto_psiEq15_nhdsGT_one p q).eventually
    (Iio_mem_nhds htarget_gt2) |>.and self_mem_nhdsWithin).exists
  have ha1 : 1 < a := ha_gt1
  have ha_lt_val : psiEq15 p q a < 2 * ((l : ℝ) + 1) ^ 2 := ha_lt
  obtain ⟨b, hb_gt, hb_ge⟩ := ((tendsto_psiEq15_atTop p q).eventually
    (Ioi_mem_nhds hqp) |>.and (Ici_mem_atTop (a + 1))).exists
  have hab : a ≤ b := by linarith [mem_Ici.mp hb_ge]
  have hmem : 2 * ((l : ℝ) + 1) ^ 2 ∈ Icc (psiEq15 p q a) (psiEq15 p q b) :=
    ⟨ha_lt_val.le, (mem_Ioi.mp hb_gt).le⟩
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc hab
    (hcont.mono fun _ hx ↦ ha1.trans_le hx.1) hmem
  have hu₀_gt1 : 1 < u₀ := ha1.trans_le hu₀_mem.1
  exact ⟨u₀, ⟨hu₀_gt1, hu₀_eq⟩, fun u ⟨hu_gt1, hu_eq⟩ ↦
    (strictMonoOn_psiEq15 hp hq).injOn hu_gt1 hu₀_gt1 (hu_eq.trans hu₀_eq.symm)⟩

/-- Strict monotonicity, boundary limits, and unique root existence for $\psi(p, q, \cdot)$
on $(1, \infty)$. -/
theorem remark_1_5 {p q : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p) :
    StrictMonoOn (psiEq15 p q) (Ioi 1) ∧
      Tendsto (psiEq15 p q) (𝓝[>] 1) (𝓝 2) ∧
      Tendsto (psiEq15 p q) atTop (𝓝 (q - p)) ∧
      ∃! u : ℝ, 1 < u ∧ psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2 :=
  ⟨strictMonoOn_psiEq15 hp hq, tendsto_psiEq15_nhdsGT_one p q,
   tendsto_psiEq15_atTop p q, existsUnique_psiEq15_eq hp hq hl hqp⟩

/-- Unique root $u \in (1, \infty)$ of $\psi(p, q, u) = 2(l + 1)^2$ (defaulting to $1$
outside the bifurcation regime). -/
noncomputable def uThresholdPQL (p q : ℝ) (l : ℕ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, 1 < u ∧ psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2 then
    Classical.choose h else 1

theorem uThresholdPQL_def (p q : ℝ) (l : ℕ) :
    uThresholdPQL p q l = (by
      classical
      exact if h : ∃ u : ℝ, 1 < u ∧ psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2 then
        Classical.choose h else 1) := rfl

/-- Specification of `uThresholdPQL p q l` on its domain. -/
theorem uThresholdPQL_spec {p q : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p) :
    1 < uThresholdPQL p q l ∧ psiEq15 p q (uThresholdPQL p q l) = 2 * ((l : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_psiEq15_eq hp hq hl hqp
  have hex : ∃ u : ℝ, 1 < u ∧ psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2 := ⟨u, hu⟩
  simpa [uThresholdPQL, hex] using Classical.choose_spec hex

/-- Uniqueness characterization of `uThresholdPQL p q l` on $(1, \infty)$. -/
theorem eq_uThresholdPQL_of_psiEq15_eq {p q u : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p)
    (hu : 1 < u) (heq : psiEq15 p q u = 2 * ((l : ℝ) + 1) ^ 2) :
    u = uThresholdPQL p q l :=
  (existsUnique_psiEq15_eq hp hq hl hqp).unique ⟨hu, heq⟩ (uThresholdPQL_spec hp hq hl hqp)

/-- Mode-$(l + 1)$ weighted bifurcation threshold $\gamma_{p, q, l}$. -/
noncomputable def gammaThresholdPQL (p q : ℝ) (l : ℕ) : ℝ :=
  let u := uThresholdPQL p q l
  2 ^ (-q) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (u ^ (2 - 2 * p) - u ^ (-2 - 2 * p))

theorem gammaThresholdPQL_def (p q : ℝ) (l : ℕ) :
    gammaThresholdPQL p q l =
      2 ^ (-q) * (uThresholdPQL p q l ^ 2 + uThresholdPQL p q l ^ (-2 : ℝ)) ^ (q - 1) *
        (uThresholdPQL p q l ^ (2 - 2 * p) - uThresholdPQL p q l ^ (-2 - 2 * p)) := rfl

/-- When $q = 1$, $\gamma_{p, 1, l} = \gamma_{p, l}$. -/
theorem gammaThresholdPQL_one_eq_gammaThresholdPL {p : ℝ} {l : ℕ}
    (hp : p < -1) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < 1 - p) :
    gammaThresholdPQL p 1 l = gammaThresholdPL p l := by
  obtain ⟨hu_gt1, hpsi⟩ := uThresholdPQL_spec hp le_rfl hl hqp
  set u := uThresholdPQL p 1 l
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  rw [psiEq15_one_right] at hpsi
  have hp1_neg : 1 + p < 0 := by linarith
  have hu4 : u ^ (-4 : ℝ) = (2 * ((l : ℝ) + 1) ^ 2 - 1 + p) / (1 + p) := by
    rw [eq_div_iff hp1_neg.ne]; linarith
  have hu_pow : u ^ (2 - 2 * p) =
      ((2 * ((l : ℝ) + 1) ^ 2 - 1 + p) / (1 + p)) ^ ((p - 1) / 2) := by
    rw [← hu4, ← Real.rpow_mul hu_pos.le]; congr 1; ring
  have hdiff : u ^ (2 - 2 * p) - u ^ (-2 - 2 * p) = u ^ (2 - 2 * p) * (1 - u ^ (-4 : ℝ)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hu_pos]; congr 2; ring
  have h1_sub : (2 : ℝ) ^ (-(1 : ℝ)) * (1 - u ^ (-4 : ℝ)) =
      (1 - ((l : ℝ) + 1) ^ 2) / (1 + p) := by
    rw [hu4, Real.rpow_neg_one]; field_simp [hp1_neg.ne]; ring
  rw [gammaThresholdPQL_def, gammaThresholdPL_def, sub_self, Real.rpow_zero, mul_one]
  change (2 : ℝ) ^ (-(1 : ℝ)) * (u ^ (2 - 2 * p) - u ^ (-2 - 2 * p)) = _
  rw [hdiff, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(1 : ℝ))) (u ^ (2 - 2 * p)), mul_assoc,
    h1_sub, hu_pow, mul_comm]


end Papers.arxiv_2405_04301
