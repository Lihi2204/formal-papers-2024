module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Desingularized ODE Remainder and Local Lipschitz Center Graph

Defines under standard Lean axioms the nonlinear remainder `desingNonlinear` of the desingularized
three-dimensional ODE system at the equilibrium `(0, 0, 0)` (eigenvalues `0, 0, -c`) and constructs
the local Lipschitz center invariant graph `centerGraph` (`k(p, q)`) via a Banach contraction
mapping on exponentially weighted bounded continuous curves over `(-∞, 0]`.

## Main declarations

* `Papers.«arxiv-2407.10218».desingNonlinear`: nonlinear remainder `F(p, q, r)` of the
  desingularized system.
* `Papers.«arxiv-2407.10218».desingCutoffRadius`, `Papers.«arxiv-2407.10218».desingCutoff`:
  radially retracted cutoff nonlinearity on `(ℝ × ℝ) × ℝ`.
* `Papers.«arxiv-2407.10218».centerGraph`: the local center-manifold graph `k(p, q)` constructed by
  Banach contraction on exponentially weighted curves over `Iic 0`.
* `Papers.«arxiv-2407.10218».lipschitzWith_centerGraph`: `centerGraph D c` is `2`-Lipschitz with
  `centerGraph D c (0, 0) = 0`.
* `Papers.«arxiv-2407.10218».centerGraph_eq_of_lpFixedPt`: exposes the retracted Lyapunov–Perron
  fixed point representation of `centerGraph D c (p, q)` for downstream invariant-manifold proofs.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 3.2):
  `eq-manifold` and the invariant center graph `k(p, q)` used in `prop-uniq`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

section DesingSystem

/-- Nonlinear remainder of the desingularized three-dimensional ODE system on `(ℝ × ℝ) × ℝ`:
`(((-D/c) q² (p+r+1)², c D (-p-q)(p+r+1) q), (D/c) q² (p+r+1)²)`. -/
@[expose] noncomputable def desingNonlinear (D c : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  let p := x.1.1
  let q := x.1.2
  let r := x.2
  ((-D / c * q ^ 2 * (p + r + 1) ^ 2,
    c * D * (-p - q) * (p + r + 1) * q),
   D / c * q ^ 2 * (p + r + 1) ^ 2)

theorem desingNonlinear_def (D c : ℝ) (x : (ℝ × ℝ) × ℝ) :
    desingNonlinear D c x =
      ((-D / c * x.1.2 ^ 2 * (x.1.1 + x.2 + 1) ^ 2,
        c * D * (-x.1.1 - x.1.2) * (x.1.1 + x.2 + 1) * x.1.2),
       D / c * x.1.2 ^ 2 * (x.1.1 + x.2 + 1) ^ 2) :=
  rfl

/-- At the origin, `desingNonlinear D c` vanishes. -/
@[simp]
theorem desingNonlinear_zero (D c : ℝ) : desingNonlinear D c 0 = 0 := by
  simp [desingNonlinear]

/-- `desingNonlinear D c` is continuous everywhere. -/
theorem continuous_desingNonlinear (D c : ℝ) : Continuous (desingNonlinear D c) := by
  unfold desingNonlinear
  fun_prop

/-- `desingNonlinear D c` is `C¹` everywhere. -/
theorem contDiff_desingNonlinear (D c : ℝ) : ContDiff ℝ 1 (desingNonlinear D c) := by
  unfold desingNonlinear
  fun_prop

/-- Explicit local Lipschitz constant for `desingNonlinear D c` on `closedBall 0 δ`
(`0 ≤ δ ≤ 1/2`). -/
theorem lipschitzOnWith_desingNonlinear {D c δ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    LipschitzOnWith
      ⟨(12 * D / c + 10 * c * D) * δ, by positivity⟩
      (desingNonlinear D c) (closedBall 0 δ) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  rcases x with ⟨⟨p₁, q₁⟩, r₁⟩
  rcases y with ⟨⟨p₂, q₂⟩, r₂⟩
  have hp₁ : |p₁| ≤ δ := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hq₁ : |q₁| ≤ δ := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hr₁ : |r₁| ≤ δ := (le_max_right _ _).trans hx
  have hp₂ : |p₂| ≤ δ := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hq₂ : |q₂| ≤ δ := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hr₂ : |r₂| ≤ δ := (le_max_right _ _).trans hy
  set d := dist ((p₁, q₁), r₁) ((p₂, q₂), r₂)
  have hdp : |p₁ - p₂| ≤ d :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_refl d))
  have hdq : |q₁ - q₂| ≤ d :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_refl d))
  have hdr : |r₁ - r₂| ≤ d := (le_max_right _ _).trans (le_refl d)
  have hd0 : 0 ≤ d := dist_nonneg
  have ha₁ : |p₁ + r₁ + 1| ≤ 2 := by
    have := abs_le.mp hp₁
    have := abs_le.mp hr₁
    rw [abs_le]; constructor <;> linarith
  have ha₂ : |p₂ + r₂ + 1| ≤ 2 := by
    have := abs_le.mp hp₂
    have := abs_le.mp hr₂
    rw [abs_le]; constructor <;> linarith
  have hb₁ : |-p₁ - q₁| ≤ 2 * δ := by
    have := abs_le.mp hp₁
    have := abs_le.mp hq₁
    rw [abs_le]; constructor <;> linarith
  have hb₂ : |-p₂ - q₂| ≤ 2 * δ := by
    have := abs_le.mp hp₂
    have := abs_le.mp hq₂
    rw [abs_le]; constructor <;> linarith
  have hquad : |q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2| ≤ 12 * δ * d := by
    have hsplit : q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2 =
        (q₁ - q₂) * (q₁ + q₂) * (p₁ + r₁ + 1) ^ 2 +
          q₂ ^ 2 * ((p₁ + r₁ + 1) + (p₂ + r₂ + 1)) * ((p₁ - p₂) + (r₁ - r₂)) := by ring
    rw [hsplit]
    have h1 : |(q₁ - q₂) * (q₁ + q₂) * (p₁ + r₁ + 1) ^ 2| ≤ 8 * δ * d := by
      rw [abs_mul, abs_mul, abs_pow]
      have hqsum : |q₁ + q₂| ≤ 2 * δ := (abs_add_le q₁ q₂).trans (by linarith)
      have ha₁sq : |p₁ + r₁ + 1| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (p₁ + r₁ + 1)]
      calc |q₁ - q₂| * |q₁ + q₂| * |p₁ + r₁ + 1| ^ 2
          ≤ d * (2 * δ) * 4 := by gcongr
        _ = 8 * δ * d := by ring
    have h2 : |q₂ ^ 2 * ((p₁ + r₁ + 1) + (p₂ + r₂ + 1)) * ((p₁ - p₂) + (r₁ - r₂))| ≤
        8 * δ ^ 2 * d := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq₂sq : |q₂| ^ 2 ≤ δ ^ 2 := by nlinarith [abs_nonneg q₂]
      have hasum : |(p₁ + r₁ + 1) + (p₂ + r₂ + 1)| ≤ 4 :=
        (abs_add_le _ _).trans (by linarith)
      have hdsum : |(p₁ - p₂) + (r₁ - r₂)| ≤ 2 * d := (abs_add_le _ _).trans (by linarith)
      calc |q₂| ^ 2 * |(p₁ + r₁ + 1) + (p₂ + r₂ + 1)| * |(p₁ - p₂) + (r₁ - r₂)|
          ≤ δ ^ 2 * 4 * (2 * d) := by gcongr
        _ = 8 * δ ^ 2 * d := by ring
    calc |(q₁ - q₂) * (q₁ + q₂) * (p₁ + r₁ + 1) ^ 2 +
            q₂ ^ 2 * ((p₁ + r₁ + 1) + (p₂ + r₂ + 1)) * ((p₁ - p₂) + (r₁ - r₂))|
        ≤ |(q₁ - q₂) * (q₁ + q₂) * (p₁ + r₁ + 1) ^ 2| +
            |q₂ ^ 2 * ((p₁ + r₁ + 1) + (p₂ + r₂ + 1)) * ((p₁ - p₂) + (r₁ - r₂))| := abs_add_le _ _
      _ ≤ 8 * δ * d + 8 * δ ^ 2 * d := add_le_add h1 h2
      _ ≤ 12 * δ * d := by nlinarith [mul_nonneg hδ0 hd0]
  have hpr : |D / c * q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - D / c * q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2| ≤
      (12 * D / c) * δ * d := by
    have hfac : D / c * q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - D / c * q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2 =
        (D / c) * (q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2) := by ring
    rw [hfac, abs_mul, abs_of_pos (div_pos hD hc)]
    calc (D / c) * |q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2|
        ≤ (D / c) * (12 * δ * d) := by gcongr
      _ = (12 * D / c) * δ * d := by ring
  have hpp : |(-D / c * q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2) - (-D / c * q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2)| ≤
      (12 * D / c) * δ * d := by
    rw [show (-D / c * q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2) - (-D / c * q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2) =
        -(D / c * q₁ ^ 2 * (p₁ + r₁ + 1) ^ 2 - D / c * q₂ ^ 2 * (p₂ + r₂ + 1) ^ 2) by ring,
      abs_neg]
    exact hpr
  have hqterm : |c * D * (-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ -
      c * D * (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂| ≤ (10 * c * D) * δ * d := by
    have hsplit : (-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ - (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂ =
        ((-p₁ - q₁) - (-p₂ - q₂)) * (p₁ + r₁ + 1) * q₁ +
          (-p₂ - q₂) * ((p₁ + r₁ + 1) - (p₂ + r₂ + 1)) * q₁ +
          (-p₂ - q₂) * (p₂ + r₂ + 1) * (q₁ - q₂) := by ring
    have h1 : |((-p₁ - q₁) - (-p₂ - q₂)) * (p₁ + r₁ + 1) * q₁| ≤ 4 * δ * d := by
      rw [abs_mul, abs_mul]
      have hd1 : |(-p₁ - q₁) - (-p₂ - q₂)| ≤ 2 * d := by
        rw [show (-p₁ - q₁) - (-p₂ - q₂) = -(p₁ - p₂) - (q₁ - q₂) by ring]
        exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
      calc |(-p₁ - q₁) - (-p₂ - q₂)| * |p₁ + r₁ + 1| * |q₁|
          ≤ (2 * d) * 2 * δ := by gcongr
        _ = 4 * δ * d := by ring
    have h2 : |(-p₂ - q₂) * ((p₁ + r₁ + 1) - (p₂ + r₂ + 1)) * q₁| ≤ 4 * δ ^ 2 * d := by
      rw [abs_mul, abs_mul]
      have hd2 : |(p₁ + r₁ + 1) - (p₂ + r₂ + 1)| ≤ 2 * d := by
        rw [show (p₁ + r₁ + 1) - (p₂ + r₂ + 1) = (p₁ - p₂) + (r₁ - r₂) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      calc |-p₂ - q₂| * |(p₁ + r₁ + 1) - (p₂ + r₂ + 1)| * |q₁|
          ≤ (2 * δ) * (2 * d) * δ := by gcongr
        _ = 4 * δ ^ 2 * d := by ring
    have h3 : |(-p₂ - q₂) * (p₂ + r₂ + 1) * (q₁ - q₂)| ≤ 4 * δ * d := by
      rw [abs_mul, abs_mul]
      calc |-p₂ - q₂| * |p₂ + r₂ + 1| * |q₁ - q₂|
          ≤ (2 * δ) * 2 * d := by gcongr
        _ = 4 * δ * d := by ring
    have hcore : |(-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ - (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂| ≤
        10 * δ * d := by
      rw [hsplit]
      calc |((-p₁ - q₁) - (-p₂ - q₂)) * (p₁ + r₁ + 1) * q₁ +
              (-p₂ - q₂) * ((p₁ + r₁ + 1) - (p₂ + r₂ + 1)) * q₁ +
              (-p₂ - q₂) * (p₂ + r₂ + 1) * (q₁ - q₂)|
          ≤ |((-p₁ - q₁) - (-p₂ - q₂)) * (p₁ + r₁ + 1) * q₁ +
              (-p₂ - q₂) * ((p₁ + r₁ + 1) - (p₂ + r₂ + 1)) * q₁| +
              |(-p₂ - q₂) * (p₂ + r₂ + 1) * (q₁ - q₂)| := abs_add_le _ _
        _ ≤ (|((-p₁ - q₁) - (-p₂ - q₂)) * (p₁ + r₁ + 1) * q₁| +
              |(-p₂ - q₂) * ((p₁ + r₁ + 1) - (p₂ + r₂ + 1)) * q₁|) +
              |(-p₂ - q₂) * (p₂ + r₂ + 1) * (q₁ - q₂)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (4 * δ * d + 4 * δ ^ 2 * d) + 4 * δ * d := by gcongr
        _ ≤ 10 * δ * d := by nlinarith [mul_nonneg hδ0 hd0]
    have hfac : c * D * (-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ -
        c * D * (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂ =
        (c * D) * ((-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ -
          (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂) := by ring
    rw [hfac, abs_mul, abs_of_pos (mul_pos hc hD)]
    calc (c * D) * |(-p₁ - q₁) * (p₁ + r₁ + 1) * q₁ - (-p₂ - q₂) * (p₂ + r₂ + 1) * q₂|
        ≤ (c * D) * (10 * δ * d) := by gcongr
      _ = (10 * c * D) * δ * d := by ring
  change dist (desingNonlinear D c ((p₁, q₁), r₁)) (desingNonlinear D c ((p₂, q₂), r₂)) ≤
    (12 * D / c + 10 * c * D) * δ * d
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only [desingNonlinear]
  have hδd : 0 ≤ δ * d := mul_nonneg hδ0 hd0
  have h1_le : (12 * D / c) * δ * d ≤ (12 * D / c + 10 * c * D) * δ * d := by
    have : 0 ≤ (10 * c * D) * (δ * d) := mul_nonneg (by positivity) hδd
    linarith
  have h2_le : (10 * c * D) * δ * d ≤ (12 * D / c + 10 * c * D) * δ * d := by
    have : 0 ≤ (12 * D / c) * (δ * d) := mul_nonneg (by positivity) hδd
    linarith
  exact max_le (max_le (hpp.trans h1_le) (hqterm.trans h2_le)) (hpr.trans h1_le)

end DesingSystem

section CutoffContraction

/-- Cutoff radius `δ(D, c) > 0` chosen so the retracted nonlinearity has Lipschitz constant
at most `c / 4`. -/
@[expose] noncomputable def desingCutoffRadius (D c : ℝ) : ℝ :=
  min (1 / 2) (c / (8 * (12 * D / c + 10 * c * D + 1)))

theorem desingCutoffRadius_def (D c : ℝ) :
    desingCutoffRadius D c = min (1 / 2) (c / (8 * (12 * D / c + 10 * c * D + 1))) :=
  rfl

/-- Positivity of `desingCutoffRadius D c` for `D > 0`, `c > 0`. -/
theorem desingCutoffRadius_pos {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    0 < desingCutoffRadius D c :=
  lt_min (by norm_num) (div_pos hc (by positivity))

/-- `desingCutoffRadius D c ≤ 1 / 2`. -/
theorem desingCutoffRadius_le_half (D c : ℝ) : desingCutoffRadius D c ≤ 1 / 2 :=
  min_le_left _ _

/-- Retracted nonlinearity on `(ℝ × ℝ) × ℝ` agreeing with `desingNonlinear D c` on
`closedBall 0 (desingCutoffRadius D c)`. -/
@[expose] noncomputable def desingCutoff (D c : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  desingNonlinear D c (TauCeti.radialRetraction (desingCutoffRadius D c) x)

theorem desingCutoff_def (D c : ℝ) (x : (ℝ × ℝ) × ℝ) :
    desingCutoff D c x =
      desingNonlinear D c (TauCeti.radialRetraction (desingCutoffRadius D c) x) :=
  rfl

/-- At `0`, `desingCutoff D c 0 = 0`. -/
@[simp]
theorem desingCutoff_zero (D c : ℝ) : desingCutoff D c 0 = 0 := by
  simp [desingCutoff]

/-- On `closedBall 0 (desingCutoffRadius D c)`, `desingCutoff` agrees with `desingNonlinear`. -/
theorem desingCutoff_eq_of_mem {D c : ℝ} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ closedBall 0 (desingCutoffRadius D c)) :
    desingCutoff D c x = desingNonlinear D c x := by
  rw [desingCutoff_def, TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp hx)]

/-- Global Lipschitz bound `c / 4` for `desingCutoff D c`. -/
theorem lipschitzWith_desingCutoff {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    LipschitzWith ⟨c / 4, by positivity⟩ (desingCutoff D c) := by
  set δ := desingCutoffRadius D c
  have hδ0 : 0 ≤ δ := (desingCutoffRadius_pos hD hc).le
  have hδ1 : δ ≤ 1 / 2 := desingCutoffRadius_le_half D c
  have hLipOn := lipschitzOnWith_desingNonlinear hD hc hδ0 hδ1
  have hglob := hLipOn.comp_radialRetraction hδ0
  refine hglob.weaken ?_
  change ((12 * D / c + 10 * c * D) * δ) * 2 ≤ c / 4
  have hδ2 : δ ≤ c / (8 * (12 * D / c + 10 * c * D + 1)) := min_le_right _ _
  have hpos_den : 0 < 12 * D / c + 10 * c * D + 1 := by positivity
  calc ((12 * D / c + 10 * c * D) * δ) * 2
      ≤ ((12 * D / c + 10 * c * D) * (c / (8 * (12 * D / c + 10 * c * D + 1)))) * 2 := by
        gcongr
    _ = (c / 4) * ((12 * D / c + 10 * c * D) / (12 * D / c + 10 * c * D + 1)) := by
        have hc0 : c ≠ 0 := hc.ne'
        have hd0 : 12 * D / c + 10 * c * D + 1 ≠ 0 := hpos_den.ne'
        field_simp
        ring
    _ ≤ (c / 4) * 1 := by
        gcongr
        exact (div_le_one hpos_den).mpr (by linarith)
    _ = c / 4 := mul_one _

/-- Continuity of `desingCutoff D c`. -/
theorem continuous_desingCutoff {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    Continuous (desingCutoff D c) :=
  (lipschitzWith_desingCutoff hD hc).continuous

/-- Weighted curve space `Iic (0 : ℝ) →ᵇ ((ℝ × ℝ) × ℝ)` representing `x(u) = e^{-(c/2) u} y(u)`. -/
abbrev DesingWeightedCurve : Type := (Iic (0 : ℝ)) →ᵇ ((ℝ × ℝ) × ℝ)

/-- Unweighted curve `x(u) = exp(-(c/2) min u 0) • y(min u 0)` agreeing with
`exp(-(c/2) u) • y(u)` on `Iic 0`. -/
@[expose] noncomputable def desingUnwrapCurve (c : ℝ) (y : DesingWeightedCurve) (u : ℝ) :
    (ℝ × ℝ) × ℝ :=
  Real.exp (-(c / 2) * min u 0) • y ⟨min u 0, min_le_right _ _⟩

/-- On `u ≤ 0`, `desingUnwrapCurve` simplifies to `exp(-(c/2) u) • y ⟨u, hu⟩`. -/
theorem desingUnwrapCurve_eq_of_nonpos (c : ℝ) (y : DesingWeightedCurve) {u : ℝ} (hu : u ≤ 0) :
    desingUnwrapCurve c y u = Real.exp (-(c / 2) * u) • y ⟨u, hu⟩ := by
  simp [desingUnwrapCurve, min_eq_left hu]

/-- Unwrapping the zero weighted curve gives `0`. -/
@[simp]
theorem desingUnwrapCurve_zero (c : ℝ) (u : ℝ) :
    desingUnwrapCurve c (0 : DesingWeightedCurve) u = 0 := by
  simp [desingUnwrapCurve]

/-- Continuity of `desingUnwrapCurve c y`. -/
theorem continuous_desingUnwrapCurve (c : ℝ) (y : DesingWeightedCurve) :
    Continuous (desingUnwrapCurve c y) := by
  unfold desingUnwrapCurve
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))).smul
    (y.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))

private lemma norm_desingCutoff_unwrapCurve_le {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (y : DesingWeightedCurve) {s : ℝ} (hs : s ≤ 0) :
    ‖desingCutoff D c (desingUnwrapCurve c y s)‖ ≤
      (c / 4) * Real.exp (-(c / 2) * s) * ‖y‖ := by
  have hLip := lipschitzWith_desingCutoff hD hc
  have h1 := hLip.dist_le_mul (desingUnwrapCurve c y s) 0
  rw [desingCutoff_zero, dist_zero_right, dist_zero_right] at h1
  change ‖desingCutoff D c (desingUnwrapCurve c y s)‖ ≤
    (c / 4) * ‖desingUnwrapCurve c y s‖ at h1
  refine h1.trans ?_
  rw [desingUnwrapCurve_eq_of_nonpos c y hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc (c / 4) * (Real.exp (-(c / 2) * s) * ‖y ⟨s, hs⟩‖)
      ≤ (c / 4) * (Real.exp (-(c / 2) * s) * ‖y‖) := by
        gcongr; exact y.norm_coe_le_norm ⟨s, hs⟩
    _ = (c / 4) * Real.exp (-(c / 2) * s) * ‖y‖ := by ring

/-- Integrability of the stable-coordinate Lyapunov–Perron integrand on `Iic u`. -/
theorem integrableOn_desingStable (D c : ℝ) (hD : 0 < D) (hc : 0 < c)
    (y : DesingWeightedCurve) (u : ℝ) (hu : u ≤ 0) :
    IntegrableOn (fun s ↦ Real.exp (c * (s - u)) *
      (desingCutoff D c (desingUnwrapCurve c y s)).2) (Iic u) := by
  have hbound : IntegrableOn (fun s ↦ (c / 4) * ‖y‖ * Real.exp (-c * u) *
      Real.exp ((c / 2) * s)) (Iic u) :=
    (integrableOn_exp_mul_Iic (half_pos hc) u).const_mul _
  refine hbound.mono' ?_ ?_
  · have hcont : Continuous (fun s ↦ Real.exp (c * (s - u)) *
        (desingCutoff D c (desingUnwrapCurve c y s)).2) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_snd.comp
          ((continuous_desingCutoff hD hc).comp (continuous_desingUnwrapCurve c y)))
    exact hcont.continuousOn.aestronglyMeasurable measurableSet_Iic
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hs0 : s ≤ 0 := (mem_Iic.mp hs).trans hu
    have h2 : |(desingCutoff D c (desingUnwrapCurve c y s)).2| ≤
        (c / 4) * Real.exp (-(c / 2) * s) * ‖y‖ :=
      ((le_max_right _ _).trans (le_refl _)).trans
        (norm_desingCutoff_unwrapCurve_le hD hc y hs0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (c * (s - u)) * |(desingCutoff D c (desingUnwrapCurve c y s)).2|
        ≤ Real.exp (c * (s - u)) * ((c / 4) * Real.exp (-(c / 2) * s) * ‖y‖) := by gcongr
      _ = (c / 4) * ‖y‖ * Real.exp (-c * u) *
            (Real.exp (c * s) * Real.exp (-(c / 2) * s)) := by
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]; ring
      _ = (c / 4) * ‖y‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s) := by
          rw [← Real.exp_add]; congr 2; ring

private noncomputable def lpRaw (D c : ℝ) (pq₀ : ℝ × ℝ) (y : DesingWeightedCurve)
    (u : Iic (0 : ℝ)) : (ℝ × ℝ) × ℝ :=
  Real.exp ((c / 2) * (u : ℝ)) •
    ((pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1),
     ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
       (desingCutoff D c (desingUnwrapCurve c y s)).2)

private lemma lpRaw_center_bound {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (y₁ y₂ : DesingWeightedCurve)
    {u : ℝ} (hu : u ≤ 0) :
    Real.exp ((c / 2) * u) *
      ‖∫ s in (0 : ℝ)..u,
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)‖ ≤
      (1 / 2) * ‖y₁ - y₂‖ := by
  have hLip := lipschitzWith_desingCutoff hD hc
  have hint : IntervalIntegrable (fun s ↦ (c / 4) * Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖)
      volume u 0 :=
    Continuous.intervalIntegrable (by fun_prop) u 0
  have hbound : ∀ s ∈ uIcc u 0,
      ‖(desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).1‖ ≤
        (c / 4) * Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖ := by
    intro s hs
    have hs0 : s ≤ 0 := hs.2.trans (max_le hu le_rfl)
    have hdist := hLip.dist_le_mul (desingUnwrapCurve c y₁ s) (desingUnwrapCurve c y₂ s)
    change ‖desingCutoff D c (desingUnwrapCurve c y₁ s) -
        desingCutoff D c (desingUnwrapCurve c y₂ s)‖ ≤
      (c / 4) * ‖desingUnwrapCurve c y₁ s - desingUnwrapCurve c y₂ s‖ at hdist
    have h1 : ‖(desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
        (desingCutoff D c (desingUnwrapCurve c y₂ s)).1‖ ≤
        ‖desingCutoff D c (desingUnwrapCurve c y₁ s) -
          desingCutoff D c (desingUnwrapCurve c y₂ s)‖ :=
      le_max_left _ _
    refine h1.trans (hdist.trans ?_)
    rw [desingUnwrapCurve_eq_of_nonpos c y₁ hs0, desingUnwrapCurve_eq_of_nonpos c y₂ hs0,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcoe : ‖y₁ ⟨s, hs0⟩ - y₂ ⟨s, hs0⟩‖ ≤ ‖y₁ - y₂‖ := (y₁ - y₂).norm_coe_le_norm ⟨s, hs0⟩
    calc (c / 4) * (Real.exp (-(c / 2) * s) * ‖y₁ ⟨s, hs0⟩ - y₂ ⟨s, hs0⟩‖)
        ≤ (c / 4) * (Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖) := by gcongr
      _ = (c / 4) * Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖ := by ring
  have hnorm_eq : ‖∫ s in (0 : ℝ)..u,
      ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
        (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)‖ =
      ‖∫ s in u..0,
      ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
        (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)‖ := by
    rw [intervalIntegral.integral_symm, norm_neg]
  rw [hnorm_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hu
    (ae_of_all _ fun s hs ↦ hbound s (Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc hs)) hint
  have hint_eval : ∫ s in u..0, (c / 4) * Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖ =
      (1 / 2) * ‖y₁ - y₂‖ * (Real.exp (-(c / 2) * u) - 1) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -(1 / 2) * ‖y₁ - y₂‖ * Real.exp (-(c / 2) * s))
      (f' := fun s ↦ (c / 4) * Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖)
      (fun s _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ -(c / 2) * t) (-(c / 2)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(c / 2))
        refine (hlin.exp.const_mul (-(1 / 2) * ‖y₁ - y₂‖)).congr_deriv ?_
        ring)
      hint
    rw [hFTC]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hint_eval] at hle
  calc Real.exp ((c / 2) * u) *
        ‖∫ s in u..0,
          ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
            (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)‖
      ≤ Real.exp ((c / 2) * u) * ((1 / 2) * ‖y₁ - y₂‖ * (Real.exp (-(c / 2) * u) - 1)) := by
        gcongr
    _ = (1 / 2) * ‖y₁ - y₂‖ * (Real.exp ((c / 2) * u) * Real.exp (-(c / 2) * u) -
          Real.exp ((c / 2) * u)) := by ring
    _ = (1 / 2) * ‖y₁ - y₂‖ * (1 - Real.exp ((c / 2) * u)) := by
        rw [← Real.exp_add]
        have hsum : (c / 2) * u + -(c / 2) * u = 0 := by ring
        rw [hsum, Real.exp_zero]
    _ ≤ (1 / 2) * ‖y₁ - y₂‖ * 1 := by
        gcongr
        linarith [Real.exp_pos ((c / 2) * u)]
    _ = (1 / 2) * ‖y₁ - y₂‖ := mul_one _

private lemma lpRaw_stable_bound {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (y₁ y₂ : DesingWeightedCurve)
    {u : ℝ} (hu : u ≤ 0) :
    Real.exp ((c / 2) * u) *
      |∫ s in Iic u, Real.exp (c * (s - u)) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)| ≤
      (1 / 2) * ‖y₁ - y₂‖ := by
  have hLip := lipschitzWith_desingCutoff hD hc
  have hi₁ := integrableOn_desingStable D c hD hc y₁ u hu
  have hi₂ := integrableOn_desingStable D c hD hc y₂ u hu
  have hmaj_int : IntegrableOn
      (fun s ↦ (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s)) (Iic u) :=
    (integrableOn_exp_mul_Iic (half_pos hc) u).const_mul _
  have hpt : ∀ s ∈ Iic u,
      ‖Real.exp (c * (s - u)) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)‖ ≤
      (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s) := by
    intro s hs
    have hs0 : s ≤ 0 := (mem_Iic.mp hs).trans hu
    have hdist := hLip.dist_le_mul (desingUnwrapCurve c y₁ s) (desingUnwrapCurve c y₂ s)
    change ‖desingCutoff D c (desingUnwrapCurve c y₁ s) -
        desingCutoff D c (desingUnwrapCurve c y₂ s)‖ ≤
      (c / 4) * ‖desingUnwrapCurve c y₁ s - desingUnwrapCurve c y₂ s‖ at hdist
    have h2 : |(desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
        (desingCutoff D c (desingUnwrapCurve c y₂ s)).2| ≤
        ‖desingCutoff D c (desingUnwrapCurve c y₁ s) -
          desingCutoff D c (desingUnwrapCurve c y₂ s)‖ :=
      le_max_right _ _
    have h3 : ‖desingUnwrapCurve c y₁ s - desingUnwrapCurve c y₂ s‖ ≤
        Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖ := by
      rw [desingUnwrapCurve_eq_of_nonpos c y₁ hs0, desingUnwrapCurve_eq_of_nonpos c y₂ hs0,
        ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((y₁ - y₂).norm_coe_le_norm ⟨s, hs0⟩) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (c * (s - u)) *
          |(desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
            (desingCutoff D c (desingUnwrapCurve c y₂ s)).2|
        ≤ Real.exp (c * (s - u)) * ((c / 4) * (Real.exp (-(c / 2) * s) * ‖y₁ - y₂‖)) := by
          gcongr; exact h2.trans (hdist.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) *
            (Real.exp (c * s) * Real.exp (-(c / 2) * s)) := by
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]; ring
      _ = (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have hnorm_int : |∫ s in Iic u, Real.exp (c * (s - u)) *
      ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
        (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)| ≤
      ∫ s in Iic u, (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s) := by
    change ‖∫ s in Iic u, Real.exp (c * (s - u)) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi_diff : IntegrableOn (fun s ↦ Real.exp (c * (s - u)) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)) (Iic u) := by
      refine (hi₁.sub hi₂).congr_fun (fun s _ ↦ ?_) measurableSet_Iic
      simp only [Pi.sub_apply]
      ring
    exact setIntegral_mono_on hi_diff.norm hmaj_int measurableSet_Iic hpt
  have hmaj_eval : ∫ s in Iic u, (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * Real.exp ((c / 2) * s) =
      (1 / 2) * ‖y₁ - y₂‖ * Real.exp (-(c / 2) * u) := by
    rw [integral_const_mul, integral_exp_mul_Iic (half_pos hc) u]
    have hc0 : c ≠ 0 := hc.ne'
    calc (c / 4) * ‖y₁ - y₂‖ * Real.exp (-c * u) * (Real.exp (c / 2 * u) / (c / 2))
        = (1 / 2) * ‖y₁ - y₂‖ * (Real.exp (-c * u) * Real.exp ((c / 2) * u)) := by
          field_simp; ring
      _ = (1 / 2) * ‖y₁ - y₂‖ * Real.exp (-(c / 2) * u) := by
          rw [← Real.exp_add]; congr 2; ring
  calc Real.exp ((c / 2) * u) * |∫ s in Iic u, Real.exp (c * (s - u)) *
          ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
            (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)|
      ≤ Real.exp ((c / 2) * u) * ((1 / 2) * ‖y₁ - y₂‖ * Real.exp (-(c / 2) * u)) := by
        gcongr; exact hnorm_int.trans_eq hmaj_eval
    _ = (1 / 2) * ‖y₁ - y₂‖ * (Real.exp ((c / 2) * u) * Real.exp (-(c / 2) * u)) := by ring
    _ = (1 / 2) * ‖y₁ - y₂‖ := by rw [← Real.exp_add]; simp

private lemma continuous_lpRaw {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ)
    (y : DesingWeightedCurve) : Continuous (lpRaw D c pq₀ y) := by
  have h1 : Continuous (fun u : Iic (0 : ℝ) ↦
      ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1) := by
    have hc0 : Continuous (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1) :=
      continuous_fst.comp
        ((continuous_desingCutoff hD hc).comp (continuous_desingUnwrapCurve c y))
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_at : ContinuousOn (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1)
        (Icc ((u : ℝ) - 1) 0) :=
      hc0.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_at.norm
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨u, ⟨by linarith, u.2⟩, rfl⟩)
    refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by linarith)), fun v hv ↦ ?_⟩
    have hv_sub : |(v : ℝ) - (u : ℝ)| < min 1 (ε / (M + 1)) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hv
    have hv1 : |(v : ℝ) - (u : ℝ)| < 1 := hv_sub.trans_le (min_le_left _ _)
    have hsub : uIcc (u : ℝ) (v : ℝ) ⊆ Icc ((u : ℝ) - 1) 0 := by
      intro s hs
      have hmin : (u : ℝ) - 1 ≤ min (u : ℝ) (v : ℝ) :=
        le_min (by linarith) (by linarith [(abs_lt.mp hv1).1])
      have hmax : max (u : ℝ) (v : ℝ) ≤ 0 := max_le u.2 v.2
      exact ⟨hmin.trans hs.1, hs.2.trans hmax⟩
    have hint_0u : IntervalIntegrable (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1)
        volume 0 (u : ℝ) := hc0.intervalIntegrable _ _
    have hint_0v : IntervalIntegrable (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1)
        volume 0 (v : ℝ) := hc0.intervalIntegrable _ _
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left hint_0v hint_0u]
    calc ‖∫ s in (u : ℝ)..(v : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1‖
        ≤ M * |(v : ℝ) - (u : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hM ⟨s, hsub (uIoc_subset_uIcc hs), rfl⟩
      _ ≤ M * (ε / (M + 1)) := by
          gcongr; exact (hv_sub.trans_le (min_le_right _ _)).le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have h2 : Continuous (fun u : Iic (0 : ℝ) ↦
      ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
        (desingCutoff D c (desingUnwrapCurve c y s)).2) := by
    have hfactor : ∀ u : Iic (0 : ℝ),
        (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
          (desingCutoff D c (desingUnwrapCurve c y s)).2) =
        Real.exp (-c * (u : ℝ)) *
          ∫ s in Iic (u : ℝ), Real.exp (c * s) *
            (desingCutoff D c (desingUnwrapCurve c y s)).2 := by
      intro u
      rw [← integral_const_mul]
      congr 1 with s
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [hfactor]
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul ?_
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hint0 := integrableOn_desingStable D c hD hc y 0 le_rfl
    have hint_g : IntegrableOn
        (fun s ↦ Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) (Iic 0) := by
      simpa using hint0
    have hcont_g : Continuous
        (fun s ↦ Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_snd.comp
          ((continuous_desingCutoff hD hc).comp (continuous_desingUnwrapCurve c y)))
    have hc_at : ContinuousOn
        (fun s ↦ Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2)
        (Icc ((u : ℝ) - 1) 0) := hcont_g.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc_at.norm
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨u, ⟨by linarith, u.2⟩, rfl⟩)
    refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by linarith)), fun v hv ↦ ?_⟩
    have hv_sub : |(v : ℝ) - (u : ℝ)| < min 1 (ε / (M + 1)) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hv
    have hv1 : |(v : ℝ) - (u : ℝ)| < 1 := hv_sub.trans_le (min_le_left _ _)
    have hsub : uIcc (u : ℝ) (v : ℝ) ⊆ Icc ((u : ℝ) - 1) 0 := by
      intro s hs
      have hmin : (u : ℝ) - 1 ≤ min (u : ℝ) (v : ℝ) :=
        le_min (by linarith) (by linarith [(abs_lt.mp hv1).1])
      exact ⟨hmin.trans hs.1, hs.2.trans (max_le u.2 v.2)⟩
    have hdiff : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
        (∫ s in Iic b, Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) -
        (∫ s in Iic a, Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) =
        ∫ s in a..b, Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2 := by
      intro a b hab hb0
      have hi_a : IntegrableOn
          (fun s ↦ Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) (Iic a) :=
        hint_g.mono_set (Iic_subset_Iic.mpr (hab.trans hb0))
      have hi_ab : IntegrableOn
          (fun s ↦ Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) (Ioc a b) :=
        hint_g.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb0))
      have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
      rw [← hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi_a hi_ab,
        intervalIntegral.integral_of_le hab]
      ring
    have hbound_diff :
        ‖(∫ s in Iic (v : ℝ), Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) -
         (∫ s in Iic (u : ℝ), Real.exp (c * s) *
           (desingCutoff D c (desingUnwrapCurve c y s)).2)‖ ≤ M * |(v : ℝ) - (u : ℝ)| := by
      rcases le_or_gt (u : ℝ) (v : ℝ) with huv | hvu
      · rw [hdiff u v huv v.2]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le huv] at hs
        exact hM ⟨s, hsub (Icc_subset_uIcc (mem_Icc_of_Ioc hs)), rfl⟩
      · rw [← neg_sub (∫ s in Iic (u : ℝ), _), norm_neg, hdiff v u hvu.le u.2, abs_sub_comm]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le hvu.le] at hs
        exact hM ⟨s, hsub (Icc_subset_uIcc' (mem_Icc_of_Ioc hs)), rfl⟩
    rw [dist_eq_norm]
    calc ‖(∫ s in Iic (v : ℝ), Real.exp (c * s) * (desingCutoff D c (desingUnwrapCurve c y s)).2) -
          (∫ s in Iic (u : ℝ), Real.exp (c * s) *
            (desingCutoff D c (desingUnwrapCurve c y s)).2)‖
        ≤ M * |(v : ℝ) - (u : ℝ)| := hbound_diff
      _ ≤ M * (ε / (M + 1)) := by
          gcongr; exact (hv_sub.trans_le (min_le_right _ _)).le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hexp : Continuous (fun u : Iic (0 : ℝ) ↦ Real.exp ((c / 2) * (u : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  exact hexp.smul ((continuous_const.add h1).prodMk h2)

private lemma norm_lpRaw_le {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ)
    (y : DesingWeightedCurve) (u : Iic (0 : ℝ)) :
    ‖lpRaw D c pq₀ y u‖ ≤ ‖pq₀‖ + (1 / 2) * ‖y‖ := by
  have h1 : Real.exp ((c / 2) * (u : ℝ)) *
      ‖pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1‖ ≤
      ‖pq₀‖ + (1 / 2) * ‖y‖ := by
    have htri := norm_add_le pq₀
      (∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1)
    have hexp_le : Real.exp ((c / 2) * (u : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (half_pos hc).le u.2)
    have hc_bd := lpRaw_center_bound hD hc y 0 u.2
    simp only [desingUnwrapCurve_zero, desingCutoff_zero, Prod.fst_zero, sub_zero] at hc_bd
    calc Real.exp ((c / 2) * (u : ℝ)) *
          ‖pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1‖
        ≤ Real.exp ((c / 2) * (u : ℝ)) *
          (‖pq₀‖ + ‖∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1‖) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp ((c / 2) * (u : ℝ)) * ‖pq₀‖ +
            Real.exp ((c / 2) * (u : ℝ)) *
              ‖∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1‖ := by ring
      _ ≤ 1 * ‖pq₀‖ + (1 / 2) * ‖y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) hc_bd
      _ = ‖pq₀‖ + (1 / 2) * ‖y‖ := by ring
  have h2 : Real.exp ((c / 2) * (u : ℝ)) *
      |∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
        (desingCutoff D c (desingUnwrapCurve c y s)).2| ≤
      ‖pq₀‖ + (1 / 2) * ‖y‖ := by
    have hs_bd := lpRaw_stable_bound hD hc y 0 u.2
    simp only [desingUnwrapCurve_zero, desingCutoff_zero, Prod.snd_zero, sub_zero] at hs_bd
    linarith [norm_nonneg pq₀]
  rw [lpRaw, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Prod.norm_def, Real.norm_eq_abs,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le h1 h2

private noncomputable def lpOp (D c : ℝ) (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ)
    (y : DesingWeightedCurve) : DesingWeightedCurve where
  toFun := lpRaw D c pq₀ y
  continuous_toFun := continuous_lpRaw hD hc pq₀ y
  map_bounded' := ⟨2 * (‖pq₀‖ + (1 / 2) * ‖y‖) + 1, fun u v ↦ by
    calc dist (lpRaw D c pq₀ y u) (lpRaw D c pq₀ y v)
        ≤ ‖lpRaw D c pq₀ y u‖ + ‖lpRaw D c pq₀ y v‖ := dist_le_norm_add_norm _ _
      _ ≤ (‖pq₀‖ + (1 / 2) * ‖y‖) + (‖pq₀‖ + (1 / 2) * ‖y‖) :=
            add_le_add (norm_lpRaw_le hD hc pq₀ y u) (norm_lpRaw_le hD hc pq₀ y v)
      _ ≤ 2 * (‖pq₀‖ + (1 / 2) * ‖y‖) + 1 := by linarith⟩

private lemma lpOp_apply (D c : ℝ) (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ)
    (y : DesingWeightedCurve) (u : Iic (0 : ℝ)) :
    lpOp D c hD hc pq₀ y u = lpRaw D c pq₀ y u :=
  rfl

private lemma contractingWith_lpOp {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (lpOp D c hD hc pq₀) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have h12 : (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h12, BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro u
  have hsub1 : (pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y₁ s)).1) -
      (pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y₂ s)).1) =
      ∫ s in (0 : ℝ)..(u : ℝ),
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).1) := by
    rw [add_sub_add_left_eq_sub]
    symm
    exact intervalIntegral.integral_sub
      ((continuous_fst.comp ((continuous_desingCutoff hD hc).comp
        (continuous_desingUnwrapCurve c y₁))).intervalIntegrable _ _)
      ((continuous_fst.comp ((continuous_desingCutoff hD hc).comp
        (continuous_desingUnwrapCurve c y₂))).intervalIntegrable _ _)
  have hsub2 : (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
          (desingCutoff D c (desingUnwrapCurve c y₁ s)).2) -
      (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2) =
      ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2) := by
    rw [← integral_sub (integrableOn_desingStable D c hD hc y₁ u u.2)
      (integrableOn_desingStable D c hD hc y₂ u u.2)]
    congr 1 with s
    ring
  have hfst : Real.exp ((c / 2) * (u : ℝ)) *
      ‖∫ s in (0 : ℝ)..(u : ℝ),
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).1 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)‖ ≤
      (1 / 2) * ‖y₁ - y₂‖ :=
    lpRaw_center_bound hD hc y₁ y₂ u.2
  have hsnd : Real.exp ((c / 2) * (u : ℝ)) *
      |∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
        ((desingCutoff D c (desingUnwrapCurve c y₁ s)).2 -
          (desingCutoff D c (desingUnwrapCurve c y₂ s)).2)| ≤
      (1 / 2) * ‖y₁ - y₂‖ :=
    lpRaw_stable_bound hD hc y₁ y₂ u.2
  rw [dist_eq_norm, lpOp_apply, lpOp_apply, lpRaw, lpRaw, ← smul_sub]
  change ‖Real.exp ((c / 2) * (u : ℝ)) •
      (((pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y₁ s)).1) -
          (pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y₂ s)).1)),
        (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
            (desingCutoff D c (desingUnwrapCurve c y₁ s)).2) -
          (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
            (desingCutoff D c (desingUnwrapCurve c y₂ s)).2))‖ ≤ _
  rw [hsub1, hsub2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Prod.norm_def,
    Real.norm_eq_abs, mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  change max _ _ ≤ (1 / 2 : ℝ) * dist y₁ y₂
  rw [dist_eq_norm]
  exact max_le hfst hsnd

private noncomputable def centerCurve (D c : ℝ) (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ) :
    DesingWeightedCurve :=
  (contractingWith_lpOp hD hc pq₀).fixedPoint (lpOp D c hD hc pq₀)

private lemma centerCurve_isFixedPt {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ) :
    lpOp D c hD hc pq₀ (centerCurve D c hD hc pq₀) = centerCurve D c hD hc pq₀ :=
  (contractingWith_lpOp hD hc pq₀).fixedPoint_isFixedPt

private lemma centerCurve_norm_le {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ) :
    ‖centerCurve D c hD hc pq₀‖ ≤ 2 * ‖pq₀‖ := by
  have hfix : ‖centerCurve D c hD hc pq₀‖ ≤
      ‖pq₀‖ + (1 / 2) * ‖centerCurve D c hD hc pq₀‖ := by
    calc ‖centerCurve D c hD hc pq₀‖
        = ‖lpOp D c hD hc pq₀ (centerCurve D c hD hc pq₀)‖ := by rw [centerCurve_isFixedPt]
      _ ≤ ‖pq₀‖ + (1 / 2) * ‖centerCurve D c hD hc pq₀‖ := by
          rw [BoundedContinuousFunction.norm_le (by positivity)]
          intro u
          rw [lpOp_apply]
          exact norm_lpRaw_le hD hc pq₀ (centerCurve D c hD hc pq₀) u
  linarith

private lemma centerCurve_dist_le {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₁ pq₂ : ℝ × ℝ) :
    dist (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂) ≤ 2 * dist pq₁ pq₂ := by
  have h1 : dist (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂) ≤
      (1 / 2) * dist (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂) +
        dist pq₁ pq₂ := by
    calc dist (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂)
        = dist (lpOp D c hD hc pq₁ (centerCurve D c hD hc pq₁))
            (lpOp D c hD hc pq₂ (centerCurve D c hD hc pq₂)) := by
          rw [centerCurve_isFixedPt, centerCurve_isFixedPt]
      _ ≤ dist (lpOp D c hD hc pq₁ (centerCurve D c hD hc pq₁))
            (lpOp D c hD hc pq₁ (centerCurve D c hD hc pq₂)) +
          dist (lpOp D c hD hc pq₁ (centerCurve D c hD hc pq₂))
            (lpOp D c hD hc pq₂ (centerCurve D c hD hc pq₂)) := dist_triangle _ _ _
      _ ≤ (1 / 2) * dist (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂) +
          dist pq₁ pq₂ := by
          refine add_le_add ?_ ?_
          · have hLip := (contractingWith_lpOp hD hc pq₁).2.dist_le_mul
              (centerCurve D c hD hc pq₁) (centerCurve D c hD hc pq₂)
            have h12 : (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
            rwa [h12] at hLip
          · rw [BoundedContinuousFunction.dist_le dist_nonneg]
            intro u
            rw [lpOp_apply, lpOp_apply, lpRaw, lpRaw, dist_eq_norm, ← smul_sub]
            change ‖Real.exp ((c / 2) * (u : ℝ)) •
                (((pq₁ + ∫ s in (0 : ℝ)..(u : ℝ),
                    (desingCutoff D c (desingUnwrapCurve c (centerCurve D c hD hc pq₂) s)).1) -
                    (pq₂ + ∫ s in (0 : ℝ)..(u : ℝ),
                    (desingCutoff D c (desingUnwrapCurve c (centerCurve D c hD hc pq₂) s)).1)),
                  (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
                      (desingCutoff D c (desingUnwrapCurve c (centerCurve D c hD hc pq₂) s)).2) -
                    (∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
                      (desingCutoff D c
                        (desingUnwrapCurve c (centerCurve D c hD hc pq₂) s)).2))‖ ≤ _
            rw [add_sub_add_right_eq_sub, sub_self, norm_smul,
              Real.norm_of_nonneg (Real.exp_pos _).le, Prod.norm_def, Real.norm_eq_abs, abs_zero,
              max_eq_left (norm_nonneg _), ← dist_eq_norm]
            exact mul_le_of_le_one_left dist_nonneg
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (half_pos hc).le u.2))
  linarith

private lemma centerCurve_zero {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    centerCurve D c hD hc 0 = 0 := by
  have hnorm : ‖centerCurve D c hD hc 0‖ ≤ 0 := by
    simpa using centerCurve_norm_le hD hc 0
  exact norm_le_zero_iff.mp hnorm

/-- Local Lipschitz center invariant graph `k(p, q)` for the desingularized system, extracted at
`u = 0` from the unique weighted fixed point of the retracted Lyapunov–Perron operator. Equal to `0`
outside `0 < D ∧ 0 < c`. -/
noncomputable def centerGraph (D c : ℝ) (pq : ℝ × ℝ) : ℝ :=
  if h : 0 < D ∧ 0 < c then (centerCurve D c h.1 h.2 pq ⟨0, le_rfl⟩).2 else 0

/-- `centerGraph D c (0, 0) = 0`. -/
@[simp]
theorem centerGraph_zero (D c : ℝ) : centerGraph D c (0, 0) = 0 := by
  unfold centerGraph
  split_ifs with h
  · change (centerCurve D c h.1 h.2 0 ⟨0, le_rfl⟩).2 = 0
    rw [centerCurve_zero h.1 h.2]
    rfl
  · rfl

/-- `centerGraph D c` is globally `2`-Lipschitz on `ℝ × ℝ`. -/
theorem lipschitzWith_centerGraph (D c : ℝ) : LipschitzWith 2 (centerGraph D c) := by
  by_cases h : 0 < D ∧ 0 < c
  · refine LipschitzWith.of_dist_le_mul fun pq₁ pq₂ ↦ ?_
    unfold centerGraph
    simp_rw [dite_eq_left_of_eq_true (eq_true h)]
    have h1 : dist (centerCurve D c h.1 h.2 pq₁ ⟨0, le_rfl⟩).2
        (centerCurve D c h.1 h.2 pq₂ ⟨0, le_rfl⟩).2 ≤
        dist (centerCurve D c h.1 h.2 pq₁ ⟨0, le_rfl⟩)
          (centerCurve D c h.1 h.2 pq₂ ⟨0, le_rfl⟩) :=
      le_max_right _ _
    have h2 : dist (centerCurve D c h.1 h.2 pq₁ ⟨0, le_rfl⟩)
        (centerCurve D c h.1 h.2 pq₂ ⟨0, le_rfl⟩) ≤
        dist (centerCurve D c h.1 h.2 pq₁) (centerCurve D c h.1 h.2 pq₂) :=
      BoundedContinuousFunction.dist_coe_le_dist _
    calc dist (centerCurve D c h.1 h.2 pq₁ ⟨0, le_rfl⟩).2
          (centerCurve D c h.1 h.2 pq₂ ⟨0, le_rfl⟩).2
        ≤ dist (centerCurve D c h.1 h.2 pq₁) (centerCurve D c h.1 h.2 pq₂) := h1.trans h2
      _ ≤ 2 * dist pq₁ pq₂ := centerCurve_dist_le h.1 h.2 pq₁ pq₂
      _ = ((2 : ℝ≥0) : ℝ) * dist pq₁ pq₂ := by norm_num
  · refine LipschitzWith.of_dist_le_mul fun pq₁ pq₂ ↦ ?_
    unfold centerGraph
    simp_rw [dite_eq_right_of_eq_false (eq_false h)]
    rw [dist_self]
    positivity

/-- Continuity of `centerGraph D c`. -/
theorem continuous_centerGraph (D c : ℝ) : Continuous (centerGraph D c) :=
  (lipschitzWith_centerGraph D c).continuous

/-- Fixed-point characterization of `centerGraph`: any bounded continuous weighted curve `y` on
`Iic 0` solving the retracted Lyapunov–Perron integral equations with terminal data `(p₀, q₀)` has
second coordinate `(y 0).2 = centerGraph D c (p₀, q₀)`. -/
theorem centerGraph_eq_of_lpFixedPt {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (pq₀ : ℝ × ℝ)
    (y : DesingWeightedCurve)
    (hy : ∀ u : Iic (0 : ℝ), y u = Real.exp ((c / 2) * (u : ℝ)) •
      ((pq₀ + ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1),
       ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
         (desingCutoff D c (desingUnwrapCurve c y s)).2)) :
    (y ⟨0, le_rfl⟩).2 = centerGraph D c pq₀ := by
  have hfix : lpOp D c hD hc pq₀ y = y := by
    ext1 u
    exact (hy u).symm
  have hy_eq : y = centerCurve D c hD hc pq₀ :=
    (contractingWith_lpOp hD hc pq₀).fixedPoint_unique hfix
  unfold centerGraph
  rw [dite_eq_left_of_eq_true (eq_true ⟨hD, hc⟩), ← hy_eq]

end CutoffContraction

end Papers.arxiv_2407_10218
