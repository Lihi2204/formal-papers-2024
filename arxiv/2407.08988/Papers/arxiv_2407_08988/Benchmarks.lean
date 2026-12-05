module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical Benchmarks, Potentials, and Reaction Terms (`arXiv:2407.08988v1`, Sections 3.2–3.3)

Analytical exact solutions, jump-discontinuous benchmarks, potential functions, initial data, and
Allen–Cahn nonlinearities from Sections 3.2 and 3.3 of Hongbin Chen, Changtao Sheng, and Li-Lian
Wang, *FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One
Dimension* (`arXiv:2407.08988v1`):

1. **Example 1** (`ex1ExactSol`): smooth manufactured solution `x ^ 2 * (1 - x) ^ 2` on `(0, 1)`.
2. **Example 2** (`ex2ExactSol`, `boxKernel`): discontinuous exact solution `2 * x ^ 2`
   (`x < 1 / 2`) vs `(1 - x) ^ 2` (`1 / 2 ≤ x`), and box kernel `3 / δ ^ 3` with unit second moment.
3. **Example 3** (`localLimitExactSol`, `fracPoissonExactSol`): local-limit ODE solution
   `1 - t ^ 2` for `-u'' = 2` (Case 1) and global-limit fractional Poisson benchmark
   `(1 - x ^ 2)_+ ^ α / Γ(2 * α + 1)` (Case 2).
4. **Example 4** (`helmholtzPotSin`, `helmholtzPotPiecewise`): smooth and piecewise-constant
   Helmholtz potentials.
5. **Section 3.3** (`allenCahnPotential`, `allenCahnReaction`, `allenCahnInitData`): double-well
   potential `F(u) = (1 / 4) * (u ^ 2 - 1) ^ 2`, cubic reaction `f(u) = F'(u) = u ^ 3 - u`, and
   Gaussian initial data `u₀(x) = exp (-100 * x ^ 2)`.

## Main declarations

* `ex1ExactSol`, `contDiff_ex1ExactSol`, `hasDerivAt_ex1ExactSol`, `deriv_deriv_ex1ExactSol`
* `ex2ExactSol`, `ex2ExactSol_jump_at_half`, `boxKernel`, `integral_sq_mul_boxKernel`
* `localLimitExactSol`, `neg_deriv_deriv_localLimitExactSol`, `fracPoissonExactSol`,
  `continuous_fracPoissonExactSol`
* `helmholtzPotSin`, `helmholtzPotPiecewise`, `helmholtzPotPiecewise_branches`
* `allenCahnPotential`, `allenCahnReaction`, `hasDerivAt_allenCahnPotential`,
  `deriv_allenCahnPotential`, `allenCahnInitData`, `contDiff_and_integrable_allenCahnInitData`

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 3.2 Example 1: `ex1ExactSol`.
- Section 3.2 Example 2: `ex2ExactSol`, `boxKernel`.
- Section 3.2 Example 3 Case 1: `localLimitExactSol`.
- Section 3.2 Example 3 Case 2: `fracPoissonExactSol`.
- Section 3.2 Example 4: `helmholtzPotSin`, `helmholtzPotPiecewise`.
- Section 3.3: `allenCahnPotential`, `allenCahnReaction`, `allenCahnInitData`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_08988

/-! ### 1. Example 1: smooth manufactured solution `x ^ 2 * (1 - x) ^ 2` -/

/-- Exact manufactured polynomial profile `u(x) = x ^ 2 * (1 - x) ^ 2` on `(0, 1)`. -/
def ex1ExactSol (x : ℝ) : ℝ := x ^ 2 * (1 - x) ^ 2

/-- Definitional expansion of `ex1ExactSol`. -/
theorem ex1ExactSol_def : ex1ExactSol = fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 := rfl

/-- Evaluation formula for `ex1ExactSol`. -/
@[simp, grind =]
theorem ex1ExactSol_apply (x : ℝ) : ex1ExactSol x = x ^ 2 * (1 - x) ^ 2 := rfl

/-- Endpoint vanishing `ex1ExactSol 0 = 0`. -/
theorem ex1ExactSol_zero : ex1ExactSol 0 = 0 := by norm_num

/-- Endpoint vanishing `ex1ExactSol 1 = 0`. -/
theorem ex1ExactSol_one : ex1ExactSol 1 = 0 := by norm_num

/-- Midpoint symmetry `ex1ExactSol (1 - x) = ex1ExactSol x`. -/
theorem ex1ExactSol_symm (x : ℝ) : ex1ExactSol (1 - x) = ex1ExactSol x := by
  simp only [ex1ExactSol_apply]; ring

/-- Nonnegativity `0 ≤ ex1ExactSol x` for every `x : ℝ`. -/
theorem ex1ExactSol_nonneg (x : ℝ) : 0 ≤ ex1ExactSol x := by
  rw [ex1ExactSol_apply]; positivity

/-- Smoothness (`ContDiff ℝ ⊤`) of `ex1ExactSol`. -/
theorem contDiff_ex1ExactSol : ContDiff ℝ ⊤ ex1ExactSol := by
  rw [ex1ExactSol_def]; fun_prop

/-- First derivative formula `HasDerivAt ex1ExactSol (2 * x * (1 - x) * (1 - 2 * x)) x`. -/
theorem hasDerivAt_ex1ExactSol (x : ℝ) :
    HasDerivAt ex1ExactSol (2 * x * (1 - x) * (1 - 2 * x)) x := by
  rw [ex1ExactSol_def]
  have h1 := hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) * (-1)) x := by
    convert ((hasDerivAt_id' x).const_sub (1 : ℝ)).fun_pow 2 using 1
    norm_num
  convert h1.mul h2 using 1
  norm_num; ring

/-- First derivative of `ex1ExactSol` vanishes at both endpoints `0` and `1`. -/
theorem deriv_ex1ExactSol_endpoints :
    deriv ex1ExactSol 0 = 0 ∧ deriv ex1ExactSol 1 = 0 :=
  ⟨by rw [(hasDerivAt_ex1ExactSol 0).deriv]; norm_num,
   by rw [(hasDerivAt_ex1ExactSol 1).deriv]; norm_num⟩

/-- Second derivative formula `deriv (deriv ex1ExactSol) x = 2 - 12 * x + 12 * x ^ 2`. -/
theorem deriv_deriv_ex1ExactSol (x : ℝ) :
    deriv (deriv ex1ExactSol) x = 2 - 12 * x + 12 * x ^ 2 := by
  have hd : deriv ex1ExactSol = fun t : ℝ ↦ 2 * t * (1 - t) * (1 - 2 * t) :=
    funext fun t ↦ (hasDerivAt_ex1ExactSol t).deriv
  rw [hd]
  have h : HasDerivAt (fun t : ℝ ↦ 2 * t - 6 * t ^ 2 + 4 * t ^ 3) (2 - 12 * x + 12 * x ^ 2) x := by
    convert (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      ((hasDerivAt_pow 3 x).const_mul 4) using 1
    norm_num; ring
  have hpoly : (fun t : ℝ ↦ 2 * t * (1 - t) * (1 - 2 * t)) =
      fun t : ℝ ↦ 2 * t - 6 * t ^ 2 + 4 * t ^ 3 := by ext t; ring
  rw [hpoly]; exact h.deriv

/-! ### 2. Discontinuous exact solution and box kernel `3 / δ ^ 3` -/

/-- Piecewise-quadratic jump-discontinuous benchmark profile on `(0, 1)`. -/
def ex2ExactSol (x : ℝ) : ℝ := if x < 1 / 2 then 2 * x ^ 2 else (1 - x) ^ 2

/-- Definitional expansion of `ex2ExactSol`. -/
theorem ex2ExactSol_def :
    ex2ExactSol = fun x : ℝ ↦ if x < 1 / 2 then 2 * x ^ 2 else (1 - x) ^ 2 := rfl

/-- Evaluation formula for `ex2ExactSol`. -/
@[simp, grind =]
theorem ex2ExactSol_apply (x : ℝ) :
    ex2ExactSol x = if x < 1 / 2 then 2 * x ^ 2 else (1 - x) ^ 2 := rfl

/-- Endpoint vanishing of `ex2ExactSol` at `0` and `1`. -/
theorem ex2ExactSol_endpoints : ex2ExactSol 0 = 0 ∧ ex2ExactSol 1 = 0 := by
  norm_num [ex2ExactSol_apply]

/-- Jump discontinuity of `ex2ExactSol` at `x = 1 / 2`: left limit is `1 / 2` while right limit
and value at `1 / 2` equal `1 / 4`. -/
theorem ex2ExactSol_jump_at_half :
    Filter.Tendsto ex2ExactSol (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (1 / 2)) ∧
      Filter.Tendsto ex2ExactSol (nhdsWithin (1 / 2) (Set.Ici (1 / 2))) (nhds (1 / 4)) ∧
      ex2ExactSol (1 / 2) = 1 / 4 := by
  refine ⟨?_, ?_, by norm_num [ex2ExactSol_apply]⟩
  · have hlim : Filter.Tendsto (fun x : ℝ ↦ 2 * x ^ 2) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
        (nhds (1 / 2)) := by
      convert (by fun_prop : Continuous (fun x : ℝ ↦ 2 * x ^ 2)).continuousWithinAt.tendsto
        using 2; norm_num
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    rw [ex2ExactSol_apply, ite_eq_left (Set.mem_Iio.mp hx)]
  · have hlim : Filter.Tendsto (fun x : ℝ ↦ (1 - x) ^ 2) (nhdsWithin (1 / 2) (Set.Ici (1 / 2)))
        (nhds (1 / 4)) := by
      convert (by fun_prop : Continuous (fun x : ℝ ↦ (1 - x) ^ 2)).continuousWithinAt.tendsto
        using 2; norm_num
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    rw [ex2ExactSol_apply, ite_eq_right (not_lt.mpr (Set.mem_Ici.mp hx))]

/-- Constant box potential kernel `ρ_δ(s) = 3 / δ ^ 3` with unit second moment on `[0, δ]`. -/
def boxKernel (δ _s : ℝ) : ℝ := 3 / δ ^ 3

/-- Definitional expansion of `boxKernel`. -/
theorem boxKernel_def (δ s : ℝ) : boxKernel δ s = 3 / δ ^ 3 := rfl

/-- Evaluation formula for `boxKernel`. -/
@[simp, grind =]
theorem boxKernel_apply (δ s : ℝ) : boxKernel δ s = 3 / δ ^ 3 := rfl

/-- Unit second-moment normalization `∫ s in 0..δ, s ^ 2 * boxKernel δ s = 1` for `0 < δ`. -/
theorem integral_sq_mul_boxKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, s ^ 2 * boxKernel δ s = 1 := by
  have h1 : (fun s : ℝ ↦ s ^ 2 * boxKernel δ s) = fun s : ℝ ↦ (3 / δ ^ 3) * s ^ 2 := by
    ext s; simp [boxKernel_apply, mul_comm]
  rw [h1, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
  field_simp [hδ.ne']; norm_num; ring

/-! ### 3. Local-limit ODE (Example 3, Case 1) and fractional Poisson (Example 3, Case 2) -/

/-- Exact solution `u(t) = 1 - t ^ 2` of `-u''(t) = 2` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
def localLimitExactSol (t : ℝ) : ℝ := 1 - t ^ 2

/-- Definitional expansion of `localLimitExactSol`. -/
theorem localLimitExactSol_def : localLimitExactSol = fun t : ℝ ↦ 1 - t ^ 2 := rfl

/-- Evaluation formula for `localLimitExactSol`. -/
@[simp, grind =]
theorem localLimitExactSol_apply (t : ℝ) : localLimitExactSol t = 1 - t ^ 2 := rfl

/-- Homogeneous Dirichlet condition `localLimitExactSol (-1) = 0`. -/
theorem localLimitExactSol_neg_one : localLimitExactSol (-1) = 0 := by
  norm_num [localLimitExactSol_apply]

/-- Homogeneous Dirichlet condition `localLimitExactSol 1 = 0`. -/
theorem localLimitExactSol_one : localLimitExactSol 1 = 0 := by
  norm_num [localLimitExactSol_apply]

/-- Smoothness (`ContDiff ℝ ⊤`) of `localLimitExactSol`. -/
theorem contDiff_localLimitExactSol : ContDiff ℝ ⊤ localLimitExactSol := by
  rw [localLimitExactSol_def]; fun_prop

/-- Pointwise derivative `HasDerivAt localLimitExactSol (-2 * t) t`. -/
theorem hasDerivAt_localLimitExactSol (t : ℝ) : HasDerivAt localLimitExactSol (-2 * t) t := by
  rw [localLimitExactSol_def]
  convert (hasDerivAt_pow 2 t).const_sub (1 : ℝ) using 1; ring

/-- First derivative formula `deriv localLimitExactSol = fun t ↦ -2 * t`. -/
theorem deriv_localLimitExactSol : deriv localLimitExactSol = fun t ↦ -2 * t :=
  funext fun t ↦ (hasDerivAt_localLimitExactSol t).deriv

/-- Second derivative formula `deriv (deriv localLimitExactSol) = fun _ ↦ -2`. -/
theorem deriv_deriv_localLimitExactSol : deriv (deriv localLimitExactSol) = fun _ ↦ -2 := by
  rw [deriv_localLimitExactSol]; ext t
  have h := (hasDerivAt_id t).const_mul (-2 : ℝ); rw [mul_one] at h; exact h.deriv

/-- Verification of the benchmark ODE `-u''(t) = 2` for `localLimitExactSol`. -/
theorem neg_deriv_deriv_localLimitExactSol (t : ℝ) : -deriv (deriv localLimitExactSol) t = 2 := by
  rw [deriv_deriv_localLimitExactSol]; norm_num

/-- Fractional Poisson benchmark profile `u(x) = (1 - x ^ 2)_+ ^ α / Γ(2 * α + 1)` on `(-1, 1)`. -/
def fracPoissonExactSol (α x : ℝ) : ℝ := (max (1 - x ^ 2) 0) ^ α / Real.Gamma (2 * α + 1)

/-- Definitional expansion of `fracPoissonExactSol`. -/
theorem fracPoissonExactSol_def (α : ℝ) :
    fracPoissonExactSol α = fun x : ℝ ↦ (max (1 - x ^ 2) 0) ^ α / Real.Gamma (2 * α + 1) := rfl

/-- Evaluation formula for `fracPoissonExactSol`. -/
@[simp, grind =]
theorem fracPoissonExactSol_apply (α x : ℝ) :
    fracPoissonExactSol α x = (max (1 - x ^ 2) 0) ^ α / Real.Gamma (2 * α + 1) := rfl

/-- Exterior vanishing of `fracPoissonExactSol` whenever `1 ≤ |x|` and `α ≠ 0`. -/
theorem fracPoissonExactSol_eq_zero_of_one_le_abs {α x : ℝ} (hα : α ≠ 0) (hx : 1 ≤ |x|) :
    fracPoissonExactSol α x = 0 := by
  have hx2 : 1 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x]
  rw [fracPoissonExactSol_apply, max_eq_right hx2, Real.zero_rpow hα, zero_div]

/-- Evenness `fracPoissonExactSol α (-x) = fracPoissonExactSol α x`. -/
theorem fracPoissonExactSol_neg (α x : ℝ) :
    fracPoissonExactSol α (-x) = fracPoissonExactSol α x := by
  simp only [fracPoissonExactSol_apply, neg_sq]

/-- Strict positivity of `fracPoissonExactSol α x` on `(-1, 1)` for `0 < α`. -/
theorem fracPoissonExactSol_pos_of_abs_lt_one {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    0 < fracPoissonExactSol α x := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [fracPoissonExactSol_apply, max_eq_left hx2.le]
  exact div_pos (Real.rpow_pos_of_pos hx2 α) (Real.Gamma_pos_of_pos (by linarith))

/-- Continuity of `fracPoissonExactSol α` on `ℝ` for `0 < α`. -/
theorem continuous_fracPoissonExactSol {α : ℝ} (hα : 0 < α) :
    Continuous (fracPoissonExactSol α) := by
  rw [fracPoissonExactSol_def]
  exact ((continuous_const.sub (continuous_pow 2)).max continuous_const).rpow_const
    (fun _ ↦ Or.inr hα.le) |>.div_const _

/-! ### 4. Nonlocal Helmholtz potentials (Example 4) -/

/-- Continuous Helmholtz potential `n(x) = sin x`. -/
def helmholtzPotSin (x : ℝ) : ℝ := Real.sin x

/-- Definitional expansion of `helmholtzPotSin`. -/
theorem helmholtzPotSin_def : helmholtzPotSin = Real.sin := rfl

/-- Evaluation formula for `helmholtzPotSin`. -/
@[simp, grind =]
theorem helmholtzPotSin_apply (x : ℝ) : helmholtzPotSin x = Real.sin x := rfl

/-- Piecewise-constant Helmholtz potential (`0.5` for `x < 0`, `1` for `0 < x`, `0` at `0`). -/
def helmholtzPotPiecewise (x : ℝ) : ℝ :=
  if x < 0 then 1 / 2 else if 0 < x then 1 else 0

/-- Definitional expansion of `helmholtzPotPiecewise`. -/
theorem helmholtzPotPiecewise_def :
    helmholtzPotPiecewise = fun x : ℝ ↦ if x < 0 then 1 / 2 else if 0 < x then 1 else 0 := rfl

/-- Evaluation formula for `helmholtzPotPiecewise`. -/
@[simp, grind =]
theorem helmholtzPotPiecewise_apply (x : ℝ) :
    helmholtzPotPiecewise x = if x < 0 then 1 / 2 else if 0 < x then 1 else 0 := rfl

/-- Branch formulas `1 / 2` for `x < 0` and `1` for `0 < x` of `helmholtzPotPiecewise`. -/
theorem helmholtzPotPiecewise_branches :
    (∀ x < 0, helmholtzPotPiecewise x = 1 / 2) ∧
      (∀ x > 0, helmholtzPotPiecewise x = 1) :=
  ⟨fun _ hx ↦ by rw [helmholtzPotPiecewise_apply, ite_eq_left hx],
   fun x hx ↦ by
     rw [helmholtzPotPiecewise_apply, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]⟩

/-! ### 5. Allen–Cahn potential, reaction, and initial data (Section 3.3) -/

/-- Quartic double-well Ginzburg–Landau potential `F(u) = (1 / 4) * (u ^ 2 - 1) ^ 2`. -/
def allenCahnPotential (u : ℝ) : ℝ := (1 / 4 : ℝ) * (u ^ 2 - 1) ^ 2

/-- Definitional expansion of `allenCahnPotential`. -/
theorem allenCahnPotential_def :
    allenCahnPotential = fun u : ℝ ↦ (1 / 4 : ℝ) * (u ^ 2 - 1) ^ 2 := rfl

/-- Evaluation formula for `allenCahnPotential`. -/
@[simp, grind =]
theorem allenCahnPotential_apply (u : ℝ) :
    allenCahnPotential u = (1 / 4 : ℝ) * (u ^ 2 - 1) ^ 2 := rfl

/-- Cubic reaction nonlinearity `f(u) = u ^ 3 - u` of the Allen–Cahn equation. -/
def allenCahnReaction (u : ℝ) : ℝ := u ^ 3 - u

/-- Definitional expansion of `allenCahnReaction`. -/
theorem allenCahnReaction_def : allenCahnReaction = fun u : ℝ ↦ u ^ 3 - u := rfl

/-- Evaluation formula for `allenCahnReaction`. -/
@[simp, grind =]
theorem allenCahnReaction_apply (u : ℝ) : allenCahnReaction u = u ^ 3 - u := rfl

/-- Nonnegativity `0 ≤ allenCahnPotential u`. -/
theorem allenCahnPotential_nonneg (u : ℝ) : 0 ≤ allenCahnPotential u := by
  rw [allenCahnPotential_apply]; positivity

/-- Zero-set characterization `allenCahnPotential u = 0 ↔ u = 1 ∨ u = -1`. -/
theorem allenCahnPotential_eq_zero_iff {u : ℝ} :
    allenCahnPotential u = 0 ↔ u = 1 ∨ u = -1 := by
  rw [allenCahnPotential_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hq ↦ by norm_num at hq) sq_eq_one_iff.mp,
    fun hu ↦ Or.inr (sq_eq_one_iff.mpr hu)⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `allenCahnPotential`. -/
theorem contDiff_allenCahnPotential : ContDiff ℝ ⊤ allenCahnPotential := by
  rw [allenCahnPotential_def]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `allenCahnReaction`. -/
theorem contDiff_allenCahnReaction : ContDiff ℝ ⊤ allenCahnReaction := by
  rw [allenCahnReaction_def]; fun_prop

/-- Variational derivative identity `HasDerivAt allenCahnPotential (allenCahnReaction u) u`. -/
theorem hasDerivAt_allenCahnPotential (u : ℝ) :
    HasDerivAt allenCahnPotential (allenCahnReaction u) u := by
  rw [allenCahnPotential_def, allenCahnReaction_apply]
  convert (((hasDerivAt_pow 2 u).sub_const (1 : ℝ)).fun_pow 2).const_mul (1 / 4 : ℝ) using 1
  ring

/-- Global derivative identity `deriv allenCahnPotential = allenCahnReaction`. -/
theorem deriv_allenCahnPotential : deriv allenCahnPotential = allenCahnReaction :=
  funext fun u ↦ (hasDerivAt_allenCahnPotential u).deriv

/-- Gaussian initial profile `u₀(x) = exp (-100 * x ^ 2)`. -/
def allenCahnInitData (x : ℝ) : ℝ := Real.exp (-100 * x ^ 2)

/-- Definitional expansion of `allenCahnInitData`. -/
theorem allenCahnInitData_def : allenCahnInitData = fun x : ℝ ↦ Real.exp (-100 * x ^ 2) := rfl

/-- Evaluation formula for `allenCahnInitData`. -/
@[simp, grind =]
theorem allenCahnInitData_apply (x : ℝ) : allenCahnInitData x = Real.exp (-100 * x ^ 2) := rfl

/-- Strict range `(0, 1]` and peak value `u₀(0) = 1` of `allenCahnInitData`. -/
theorem allenCahnInitData_range (x : ℝ) :
    0 < allenCahnInitData x ∧ allenCahnInitData x ≤ 1 ∧ allenCahnInitData 0 = 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]), by simp⟩

/-- Smoothness (`ContDiff ℝ ⊤`) and global `L¹(ℝ)` integrability of `allenCahnInitData`. -/
theorem contDiff_and_integrable_allenCahnInitData :
    ContDiff ℝ ⊤ allenCahnInitData ∧ MeasureTheory.Integrable allenCahnInitData := by
  refine ⟨by rw [allenCahnInitData_def]; fun_prop, ?_⟩
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 100)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp [allenCahnInitData_apply])

end Papers.arxiv_2407_08988
