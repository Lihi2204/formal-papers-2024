module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2408_16172.Model
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traveling-Wave ODE, Slow-Fast System, and Layer Problem Fronts

This module formalizes the traveling-wave reduction of the modified Gatenby-Gawlinski PDE system,
its 5-dimensional slow-fast formulation, the rescaled `ν = -1` fast-front reduction, and the
`ν = 0` layer problem with its critical manifolds, normal hyperbolicity, and explicit `tanh`
heteroclinic fronts.

## Main declarations

- `SatisfiesTravelingWaveODE`, `satisfiesGGPDE_travelingWave_iff`: one-dimensional traveling-wave
  ODE in `ξ = x + ε ^ ν * c * τ` and exact equivalence with `SatisfiesGGPDE`.
- `SatisfiesFastSlowSystem`, `fastSlowVectorField`, `satisfiesTravelingWaveODE_iff_fastSlow`:
  5-dimensional slow-fast ODE and equivalence with the traveling-wave ODE.
- `fastEqP1`, `fastEqP2`, `fastEqP3Plus`, `fastEqP3Minus`, `fastEqP4Plus`, `fastEqP4Minus`:
  equilibria of the 5-dimensional slow-fast vector field.
- `SatisfiesFastFrontRescaled`, `SatisfiesFastFrontReducedODE`,
  `satisfiesFastSlowSystem_negOne_iff_rescaled`, `satisfiesFastFrontRescaled_zero_iff_reduced`:
  rescaled fast-front system for `ν = -1` and its `ε = 0` reduction on `{v = -q / c}`.
- `layerDisc`, `vPlusBranch`, `vMinusBranch`, `layerVectorField`, `SatisfiesLayerODE`,
  `SatisfiesPlanarVQODE`: layer problem, critical manifold branches, and planar `(v, q)`
  subsystem.
- `InM0Zero`, `InM0Plus`, `InM0Minus`, `InM1Zero`, `InM1Plus`, `InM1Minus`, `layerJacobian`,
  `layerVQBlock`, `hasFDerivAt_layerVectorField`: critical manifolds and normal hyperbolicity.
- `fastFrontProfile`, `fastFrontSpeed`, `fastFrontQ`, `fastFrontProfile_eq_huxleyWave`,
  `fastFront_satisfiesPlanarVQODE`, `fastFront1_satisfiesLayerODE`,
  `fastFront0_satisfiesLayerODE`: explicit `tanh` heteroclinic fronts, limits, and decay bounds.

## Source correspondence

- `main.tex` (`arXiv:2408.16172`, Section `\ref{S:E}`, equations
  `\eqref{eq:GG_twODE}`--`\eqref{eq:layer}`, Remark 2.1, and Section 2.1).

## Formalization Notes

- In `\eqref{eq:fast}` equilibrium display (Section `\ref{S:E}`), `p₃^±` and `p₄^±` list
  `q = c V^±` whereas `v' = ε^ν (q + c v) / (1 + κ - u)` requires `q = -c V^±`.
- In Remark 2.1, `\dot{q}` carries an extraneous `ε²` on `δ₂ v w`; rescaling `ξbar = ε ξ` in
  `\eqref{eq:fast}` with `ν = -1` gives `\dot{q} = -ρ v (1 - v)(v - a) + δ₂ v w`.
- In Section 2.1, the `(3, 2)` entry of the layer Jacobian omits `(1 +)` in `2(1 + a)v`, and
  `c₁(w)`/`c₀(w)` write `√(2D / ρ)` instead of the true wave speed factor `√(2 ρ D)`.
-/

namespace Papers.arxiv_2408_16172

open Filter Polynomial Set Topology

@[expose] public section

/-! ### 1. Traveling Wave ODE and 5D Slow-Fast Formulation -/

section TravelingWaveAndFastSlow

/-- Classical traveling-wave ODE system in the comoving coordinate `ξ = x + ε ^ ν * c * τ`. -/
def SatisfiesTravelingWaveODE (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧
  ∀ ξ : ℝ,
    ε ^ ν * c * deriv u ξ = reactionF δ₁ (u ξ) (w ξ) ∧
    ε ^ ν * c * deriv v ξ =
      reactionG a δ₂ ρ (v ξ) (w ξ) + deriv (fun s ↦ (1 + κ - u s) * deriv v s) ξ ∧
    ε ^ ν * c * deriv w ξ =
      reactionH δ₃ (v ξ) (w ξ) + (1 / ε ^ 2) * deriv (deriv w) ξ

theorem satisfiesTravelingWaveODE_iff (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v w : ℝ → ℝ) :
    SatisfiesTravelingWaveODE a κ δ₁ δ₂ δ₃ ρ ε ν c u v w ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧
      ∀ ξ : ℝ,
        ε ^ ν * c * deriv u ξ = reactionF δ₁ (u ξ) (w ξ) ∧
        ε ^ ν * c * deriv v ξ =
          reactionG a δ₂ ρ (v ξ) (w ξ) + deriv (fun s ↦ (1 + κ - u s) * deriv v s) ξ ∧
        ε ^ ν * c * deriv w ξ =
          reactionH δ₃ (v ξ) (w ξ) + (1 / ε ^ 2) * deriv (deriv w) ξ := Iff.rfl

private lemma diff_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

private lemma diff_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv] at hf
  exact hf.2.2.differentiable (by simp)

private lemma c2_shift_iff {f : ℝ → ℝ} (k : ℝ) :
    (∀ τ : ℝ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1 + k * τ))) ↔ ContDiff ℝ 2 f := by
  refine ⟨fun h ↦ ?_, fun hf τ ↦ hf.comp (contDiff_fst.add contDiff_const)⟩
  have hcomp : f = (fun p : ℝ × ℝ ↦ f (p.1 + k * 0)) ∘ (fun x : ℝ ↦ (x, (0 : ℝ))) := by
    ext x; simp
  rw [hcomp]
  exact (h 0).comp (contDiff_id.prodMk contDiff_const)

private lemma deriv_shift {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x m : ℝ) :
    deriv (fun t ↦ f (t + m)) x = deriv f (x + m) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + m) 1 x := by
    simpa using (hasDerivAt_id x).add_const m
  have h : HasDerivAt (fun t ↦ f (t + m)) (deriv f (x + m) * 1) x :=
    (hf (x + m)).hasDerivAt.comp x hlin
  simpa using h.deriv

private lemma deriv_tw_time {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x k τ : ℝ) :
    deriv (fun t ↦ f (x + k * t)) τ = k * deriv f (x + k * τ) := by
  have hlin : HasDerivAt (fun t ↦ x + k * t) k τ := by
    simpa using ((hasDerivAt_id τ).const_mul k).const_add x
  have h : HasDerivAt (fun t ↦ f (x + k * t)) (deriv f (x + k * τ) * k) τ :=
    (hf (x + k * τ)).hasDerivAt.comp τ hlin
  rw [h.deriv, mul_comm]

private lemma planarPartialX_tw_flux {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (κ x y m : ℝ) :
    PaperLib.PDE.planarPartialX
      (fun p : ℝ × ℝ ↦ (1 + κ - u (p.1 + m)) *
        PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ v (q.1 + m)) p.1 p.2) x y =
      deriv (fun s ↦ (1 + κ - u s) * deriv v s) (x + m) := by
  have hpx : ∀ p : ℝ × ℝ,
      PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ v (q.1 + m)) p.1 p.2 = deriv v (p.1 + m) :=
    fun p ↦ by rw [PaperLib.PDE.planarPartialX_def]; exact deriv_shift (diff_of_c2 hv) p.1 m
  rw [PaperLib.PDE.planarPartialX_def]
  have hfun : (fun t ↦ (1 + κ - u (t + m)) *
      PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ v (q.1 + m)) t y) =
      fun t ↦ (1 + κ - u (t + m)) * deriv v (t + m) := by ext t; rw [hpx (t, y)]
  rw [hfun]
  exact deriv_shift (((differentiable_const _).sub (diff_of_c2 hu)).mul (diff_deriv_of_c2 hv)) x m

private lemma planarPartialY_tw_flux (u v : ℝ → ℝ) (κ x y m : ℝ) :
    PaperLib.PDE.planarPartialY
      (fun p : ℝ × ℝ ↦ (1 + κ - u (p.1 + m)) *
        PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ v (q.1 + m)) p.1 p.2) x y = 0 := by
  have hpy : ∀ p : ℝ × ℝ,
      PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ v (q.1 + m)) p.1 p.2 = 0 := fun p ↦ by
    rw [PaperLib.PDE.planarPartialY_def]; simp
  rw [PaperLib.PDE.planarPartialY_def]
  have hfun : (fun t ↦ (1 + κ - u (x + m)) *
      PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ v (q.1 + m)) x t) = fun _ ↦ 0 := by
    ext t; rw [hpy (x, t), mul_zero]
  rw [hfun]; simp

private lemma planarLaplacian_tw {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (x y m : ℝ) :
    PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ w (p.1 + m)) (x, y) =
      deriv (deriv w) (x + m) := by
  rw [PaperLib.PDE.planarLaplacian_def, PaperLib.PDE.planarIteratedPartial_def,
    PaperLib.PDE.planarIteratedPartial_def]
  have h0 : (fun s : ℝ ↦ iteratedDeriv 0 (fun _ ↦ w (s + m)) y) = fun s ↦ w (s + m) := by
    ext s; simp [iteratedDeriv_zero]
  have h2x : iteratedDeriv 2 (fun s ↦ w (s + m)) x = deriv (deriv w) (x + m) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfun : deriv (fun s ↦ w (s + m)) = fun s ↦ deriv w (s + m) :=
      funext fun s ↦ deriv_shift (diff_of_c2 hw) s m
    rw [hfun, deriv_shift (diff_deriv_of_c2 hw) x m]
  have h2y : iteratedDeriv 0 (fun s ↦ iteratedDeriv 2 (fun _ ↦ w (s + m)) y) x = 0 := by
    rw [iteratedDeriv_zero, iteratedDeriv_succ', iteratedDeriv_one]
    have hfun : deriv (fun _ : ℝ ↦ w (x + m)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t _
    rw [hfun]; simp
  rw [h0, h2x, h2y, add_zero]

/-- A traveling-wave ansatz `(U, V, W)(x, y, τ) = (u, v, w)(x + ε ^ ν * c * τ)` solves
`SatisfiesGGPDE` if and only if `(u, v, w)` solves `SatisfiesTravelingWaveODE`. -/
theorem satisfiesGGPDE_travelingWave_iff (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v w : ℝ → ℝ) :
    SatisfiesGGPDE a κ δ₁ δ₂ δ₃ ρ ε
        (fun x _ τ ↦ u (x + ε ^ ν * c * τ))
        (fun x _ τ ↦ v (x + ε ^ ν * c * τ))
        (fun x _ τ ↦ w (x + ε ^ ν * c * τ)) ↔
      SatisfiesTravelingWaveODE a κ δ₁ δ₂ δ₃ ρ ε ν c u v w := by
  rw [satisfiesGGPDE_def, satisfiesTravelingWaveODE_iff]
  set k := ε ^ ν * c
  have hC2_iff :
      (∀ τ : ℝ,
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u (p.1 + k * τ)) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v (p.1 + k * τ)) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ w (p.1 + k * τ))) ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w := by
    simp only [forall_and, c2_shift_iff]
  constructor
  · rintro ⟨hC2, _, hEq⟩
    obtain ⟨hu, hv, hw⟩ := hC2_iff.mp hC2
    refine ⟨hu, hv, hw, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hEq ξ 0 0
    rw [deriv_tw_time (diff_of_c2 hu) ξ k 0] at h1
    rw [deriv_tw_time (diff_of_c2 hv) ξ k 0, planarPartialX_tw_flux hu hv κ ξ 0 (k * 0),
      planarPartialY_tw_flux u v κ ξ 0 (k * 0)] at h2
    rw [deriv_tw_time (diff_of_c2 hw) ξ k 0, planarLaplacian_tw hw ξ 0 (k * 0)] at h3
    simp only [mul_zero, add_zero] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hu, hv, hw, hODE⟩
    have hlin : ∀ x : ℝ, Differentiable ℝ (fun τ ↦ x + k * τ) := fun x ↦
      (differentiable_const x).add ((differentiable_const k).mul differentiable_id)
    refine ⟨hC2_iff.mpr ⟨hu, hv, hw⟩, fun x _ ↦ ⟨(diff_of_c2 hu).comp (hlin x),
      (diff_of_c2 hv).comp (hlin x), (diff_of_c2 hw).comp (hlin x)⟩, fun x y τ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hODE (x + k * τ)
    rw [deriv_tw_time (diff_of_c2 hu) x k τ, deriv_tw_time (diff_of_c2 hv) x k τ,
      deriv_tw_time (diff_of_c2 hw) x k τ, planarPartialX_tw_flux hu hv κ x y (k * τ),
      planarPartialY_tw_flux u v κ x y (k * τ), planarLaplacian_tw hw x y (k * τ), add_zero]
    exact ⟨h1, h2, h3⟩

/-- First-order 5-dimensional slow-fast traveling-wave ODE system `\eqref{eq:fast}`. -/
def SatisfiesFastSlowSystem (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v q w p : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
  Differentiable ℝ w ∧ Differentiable ℝ p ∧
  ∀ ξ : ℝ,
    ε ^ ν * deriv u ξ = (u ξ / c) * (1 - u ξ - δ₁ * w ξ) ∧
    deriv v ξ = ε ^ ν * ((q ξ + c * v ξ) / (1 + κ - u ξ)) ∧
    ε ^ ν * deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w ξ ∧
    deriv w ξ = ε * p ξ ∧
    deriv p ξ = ε * (c * ε ^ (ν + 1) * p ξ - δ₃ * (v ξ - w ξ))

theorem satisfiesFastSlowSystem_iff (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v q w p : ℝ → ℝ) :
    SatisfiesFastSlowSystem a κ δ₁ δ₂ δ₃ ρ ε ν c u v q w p ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
      Differentiable ℝ w ∧ Differentiable ℝ p ∧
      ∀ ξ : ℝ,
        ε ^ ν * deriv u ξ = (u ξ / c) * (1 - u ξ - δ₁ * w ξ) ∧
        deriv v ξ = ε ^ ν * ((q ξ + c * v ξ) / (1 + κ - u ξ)) ∧
        ε ^ ν * deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w ξ ∧
        deriv w ξ = ε * p ξ ∧
        deriv p ξ = ε * (c * ε ^ (ν + 1) * p ξ - δ₃ * (v ξ - w ξ)) := Iff.rfl

/-- Vector field on `ℝ⁵` corresponding to `\eqref{eq:fast}` for `ε ≠ 0`. -/
noncomputable def fastSlowVectorField (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (u, v, q, w, p) := x
  (ε ^ (-ν) * (u / c) * (1 - u - δ₁ * w),
   ε ^ ν * ((q + c * v) / (1 + κ - u)),
   ε ^ (-ν) * (-ρ * v * (1 - v) * (v - a) + δ₂ * v * w),
   ε * p,
   ε * (c * ε ^ (ν + 1) * p - δ₃ * (v - w)))

@[simp, grind =]
theorem fastSlowVectorField_apply (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ)
    (u v q w p : ℝ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (u, v, q, w, p) =
      (ε ^ (-ν) * (u / c) * (1 - u - δ₁ * w),
       ε ^ ν * ((q + c * v) / (1 + κ - u)),
       ε ^ (-ν) * (-ρ * v * (1 - v) * (v - a) + δ₂ * v * w),
       ε * p,
       ε * (c * ε ^ (ν + 1) * p - δ₃ * (v - w))) := rfl

/-- Exact equivalence between `SatisfiesTravelingWaveODE` and `SatisfiesFastSlowSystem` under
`q = ε ^ (-ν) * (1 + κ - u) * v' - c * v`, `p = w' / ε`. -/
theorem satisfiesTravelingWaveODE_iff_fastSlow {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} {ν : ℤ} {c : ℝ}
    {u v w : ℝ → ℝ} (hε : 0 < ε) (hc : c ≠ 0) (hreg : ∀ ξ : ℝ, 1 + κ - u ξ ≠ 0)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    SatisfiesTravelingWaveODE a κ δ₁ δ₂ δ₃ ρ ε ν c u v w ↔
      SatisfiesFastSlowSystem a κ δ₁ δ₂ δ₃ ρ ε ν c u v
        (fun ξ ↦ ε ^ (-ν) * (1 + κ - u ξ) * deriv v ξ - c * v ξ)
        w (fun ξ ↦ deriv w ξ / ε) := by
  have hu1 := diff_of_c2 hu; have hv1 := diff_of_c2 hv; have hw1 := diff_of_c2 hw
  have hv2 := diff_deriv_of_c2 hv; have hw2 := diff_deriv_of_c2 hw
  set q : ℝ → ℝ := fun ξ ↦ ε ^ (-ν) * (1 + κ - u ξ) * deriv v ξ - c * v ξ
  set p : ℝ → ℝ := fun ξ ↦ deriv w ξ / ε
  have hflux : Differentiable ℝ (fun s ↦ (1 + κ - u s) * deriv v s) :=
    ((differentiable_const (1 + κ)).sub hu1).mul hv2
  have hq_diff : Differentiable ℝ q :=
    (((differentiable_const (ε ^ (-ν))).mul ((differentiable_const (1 + κ)).sub hu1)).mul hv2).sub
      ((differentiable_const c).mul hv1)
  have heps_nu : ε ^ ν ≠ 0 := zpow_ne_zero ν hε.ne'
  have heps_inv : ε ^ ν * ε ^ (-ν) = 1 := by rw [_root_.zpow_neg, mul_inv_cancel₀ heps_nu]
  have heps_succ : ε ^ (ν + 1) = ε ^ ν * ε := by rw [zpow_add₀ hε.ne' ν 1, zpow_one]
  have hq_deriv : ∀ ξ : ℝ, ε ^ ν * deriv q ξ =
      deriv (fun s ↦ (1 + κ - u s) * deriv v s) ξ - ε ^ ν * c * deriv v ξ := fun ξ ↦ by
    have hd : deriv q ξ =
        ε ^ (-ν) * deriv (fun s ↦ (1 + κ - u s) * deriv v s) ξ - c * deriv v ξ := by
      rw [show q = fun s ↦ ε ^ (-ν) * ((1 + κ - u s) * deriv v s) - c * v s from
        funext fun s ↦ by simp only [q]; ring]
      exact (((hflux ξ).hasDerivAt.const_mul (ε ^ (-ν))).sub
        ((hv1 ξ).hasDerivAt.const_mul c)).deriv
    rw [hd]; linear_combination deriv (fun s ↦ (1 + κ - u s) * deriv v s) ξ * heps_inv
  have hp_deriv : ∀ ξ : ℝ, deriv p ξ = deriv (deriv w) ξ / ε := fun ξ ↦
    ((hw2 ξ).hasDerivAt.div_const ε).deriv
  rw [satisfiesTravelingWaveODE_iff, satisfiesFastSlowSystem_iff]
  constructor
  · rintro ⟨_, _, _, hODE⟩
    refine ⟨hu1, hv1, hq_diff, hw1, hw2.div_const ε, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hODE ξ
    have hregξ := hreg ξ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [reactionF_apply] at h1
      have h1' : ε ^ ν * (c * deriv u ξ) = c * ((u ξ / c) * (1 - u ξ - δ₁ * w ξ)) := by
        rw [← mul_assoc, h1]; field_simp [hc]
      exact mul_left_cancel₀ hc (by linear_combination h1')
    · have hq_id : q ξ + c * v ξ = ε ^ (-ν) * (1 + κ - u ξ) * deriv v ξ := by simp only [q]; ring
      rw [hq_id, _root_.zpow_neg]; field_simp [hregξ, heps_nu]
    · rw [hq_deriv ξ]; simp only [reactionG_apply] at h2; linarith
    · simp only [p]; field_simp [hε.ne']
    · rw [hp_deriv ξ, heps_succ]; simp only [p, reactionH_apply] at h3 ⊢
      field_simp [hε.ne'] at h3 ⊢; linarith
  · rintro ⟨_, _, _, _, _, hFS⟩
    refine ⟨hu, hv, hw, fun ξ ↦ ?_⟩
    obtain ⟨h1, _, h3, _, h5⟩ := hFS ξ
    refine ⟨?_, ?_, ?_⟩
    · simp only [reactionF_apply]; rw [mul_right_comm, h1]; field_simp [hc]
    · rw [hq_deriv ξ] at h3; simp only [reactionG_apply]; linarith
    · rw [hp_deriv ξ, heps_succ] at h5; simp only [p, reactionH_apply] at h5 ⊢
      field_simp [hε.ne'] at h5 ⊢; linarith

/-- Equilibrium `p₁ = (0, 0, 0, 0, 0)` of the 5D slow-fast system. -/
def fastEqP1 : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 0)

/-- Equilibrium `p₂ = (1, 0, 0, 0, 0)` of the 5D slow-fast system. -/
def fastEqP2 : ℝ × ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0, 0)

/-- Upper coexistence equilibrium `p₃⁺ = (1 - δ₁ V⁺, V⁺, -c V⁺, V⁺, 0)` of `\eqref{eq:fast}`
(correcting the sign of the `q`-coordinate from `+c V⁺` to `-c V⁺`). -/
noncomputable def fastEqP3Plus (a δ₁ δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (1 - δ₁ * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, -c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0)

/-- Lower coexistence equilibrium `p₃⁻ = (1 - δ₁ V⁻, V⁻, -c V⁻, V⁻, 0)` of `\eqref{eq:fast}`. -/
noncomputable def fastEqP3Minus (a δ₁ δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (1 - δ₁ * vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ,
    -c * vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ, 0)

/-- Upper tumor-only equilibrium `p₄⁺ = (0, V⁺, -c V⁺, V⁺, 0)` of `\eqref{eq:fast}`. -/
noncomputable def fastEqP4Plus (a δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (0, vEquilPlus a δ₂ ρ, -c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0)

/-- Lower tumor-only equilibrium `p₄⁻ = (0, V⁻, -c V⁻, V⁻, 0)` of `\eqref{eq:fast}`. -/
noncomputable def fastEqP4Minus (a δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (0, vEquilMinus a δ₂ ρ, -c * vEquilMinus a δ₂ ρ, vEquilMinus a δ₂ ρ, 0)

theorem fastSlowVectorField_fastEqP1 (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c fastEqP1 = 0 := by
  simp [fastEqP1, fastSlowVectorField_apply]

theorem fastSlowVectorField_fastEqP2 (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) (ν : ℤ) (c : ℝ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c fastEqP2 = 0 := by
  simp [fastEqP2, fastSlowVectorField_apply]

private lemma fastSlow_zero_of_reactionG {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c u v : ℝ)
    (hu : u = 0 ∨ u = 1 - δ₁ * v) (hG : reactionG a δ₂ ρ v v = 0) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (u, v, -c * v, v, 0) = 0 := by
  rw [fastSlowVectorField_apply]
  simp only [reactionG_apply] at hG
  have h1 : ε ^ (-ν) * (u / c) * (1 - u - δ₁ * v) = 0 := by
    rcases hu with rfl | rfl <;> ring
  have h2 : ε ^ ν * ((-c * v + c * v) / (1 + κ - u)) = 0 := by ring
  have h3 : ε ^ (-ν) * (-ρ * v * (1 - v) * (v - a) + δ₂ * v * v) = 0 := by
    rw [show -ρ * v * (1 - v) * (v - a) + δ₂ * v * v = 0 by linarith, mul_zero]
  have h4 : ε * 0 = 0 := mul_zero ε
  have h5 : ε * (c * ε ^ (ν + 1) * 0 - δ₃ * (v - v)) = 0 := by ring
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))

theorem fastSlowVectorField_fastEqP3Plus {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c : ℝ)
    (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (fastEqP3Plus a δ₁ δ₂ ρ c) = 0 :=
  fastSlow_zero_of_reactionG ν c _ _ (Or.inr rfl) (reactionG_vEquilPlus_eq_zero hρ hdisc)

theorem fastSlowVectorField_fastEqP3Minus {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c : ℝ)
    (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (fastEqP3Minus a δ₁ δ₂ ρ c) = 0 :=
  fastSlow_zero_of_reactionG ν c _ _ (Or.inr rfl) (reactionG_vEquilMinus_eq_zero hρ hdisc)

theorem fastSlowVectorField_fastEqP4Plus {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c : ℝ)
    (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (fastEqP4Plus a δ₂ ρ c) = 0 :=
  fastSlow_zero_of_reactionG ν c _ _ (Or.inl rfl) (reactionG_vEquilPlus_eq_zero hρ hdisc)

theorem fastSlowVectorField_fastEqP4Minus {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c : ℝ)
    (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (fastEqP4Minus a δ₂ ρ c) = 0 :=
  fastSlow_zero_of_reactionG ν c _ _ (Or.inl rfl) (reactionG_vEquilMinus_eq_zero hρ hdisc)

/-- Exhaustive classification of equilibria of `fastSlowVectorField` away from singular loci. -/
theorem fastSlowVectorField_eq_zero_iff {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ν : ℤ) (c : ℝ)
    (hε : ε ≠ 0) (hc : c ≠ 0) (hρ : ρ ≠ 0) (hδ₃ : δ₃ ≠ 0) {u v q w p : ℝ}
    (hreg : 1 + κ - u ≠ 0) :
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (u, v, q, w, p) = 0 ↔
      (u, v, q, w, p) = fastEqP1 ∨
      (u, v, q, w, p) = fastEqP2 ∨
      (0 ≤ steadyDisc a δ₂ ρ ∧
        ((u, v, q, w, p) = fastEqP3Plus a δ₁ δ₂ ρ c ∨
         (u, v, q, w, p) = fastEqP3Minus a δ₁ δ₂ ρ c ∨
         (u, v, q, w, p) = fastEqP4Plus a δ₂ ρ c ∨
         (u, v, q, w, p) = fastEqP4Minus a δ₂ ρ c)) := by
  have heps_nu : ε ^ ν ≠ 0 := zpow_ne_zero ν hε
  have heps_neg : ε ^ (-ν) ≠ 0 := zpow_ne_zero (-ν) hε
  constructor
  · intro h
    simp only [fastSlowVectorField_apply, Prod.mk_eq_zero] at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    have hp0 : p = 0 := (mul_eq_zero.mp h4).resolve_left hε
    subst hp0
    have hq0 : q = -c * v := by
      have h2' := (mul_eq_zero.mp h2).resolve_left heps_nu
      linarith [(div_eq_zero_iff.mp h2').resolve_right hreg]
    subst hq0
    have hF : reactionF δ₁ u w = 0 := by
      have h1' : (u / c) * (1 - u - δ₁ * w) = 0 :=
        (mul_eq_zero.mp (by linear_combination h1)).resolve_left heps_neg
      simp only [reactionF_apply]
      rw [show u * (1 - u) - δ₁ * u * w = c * ((u / c) * (1 - u - δ₁ * w)) by field_simp [hc],
        h1', mul_zero]
    have hG : reactionG a δ₂ ρ v w = 0 := by
      have h3' := (mul_eq_zero.mp h3).resolve_left heps_neg
      simp only [reactionG_apply]; linarith
    have hH : reactionH δ₃ v w = 0 := by
      have h5' := (mul_eq_zero.mp h5).resolve_left hε
      simp only [reactionH_apply]; linarith
    rcases (eq_steadyState_iff hρ hδ₃ u v w).mp ⟨hF, hG, hH⟩ with hP1 | hP2 | ⟨hdisc, hP⟩
    · rcases Prod.mk.inj hP1 with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
      left; simp [fastEqP1]
    · rcases Prod.mk.inj hP2 with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
      right; left; simp [fastEqP2]
    · right; right; refine ⟨hdisc, ?_⟩
      rcases hP with h | h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · rcases Prod.mk.inj h with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
      · rcases Prod.mk.inj h with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl rfl))
      · rcases Prod.mk.inj h with ⟨rfl, hvw⟩; rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h | h | ⟨hdisc, h | h | h | h⟩) <;> rw [h]
    · exact fastSlowVectorField_fastEqP1 a κ δ₁ δ₂ δ₃ ρ ε ν c
    · exact fastSlowVectorField_fastEqP2 a κ δ₁ δ₂ δ₃ ρ ε ν c
    · exact fastSlowVectorField_fastEqP3Plus ν c hρ hdisc
    · exact fastSlowVectorField_fastEqP3Minus ν c hρ hdisc
    · exact fastSlowVectorField_fastEqP4Plus ν c hρ hdisc
    · exact fastSlowVectorField_fastEqP4Minus ν c hρ hdisc

end TravelingWaveAndFastSlow

/-! ### 2. Remark 2.1: Fast Traveling Fronts (`ν = -1`) -/

section FastFrontRescaling

/-- Rescaled fast-front system in `ξbar = ε * ξ` for `ν = -1` (Remark 2.1, without the
extraneous `ε²` factor in the `q̇` equation). -/
def SatisfiesFastFrontRescaled (a κ δ₁ δ₂ δ₃ ρ ε c : ℝ) (u v q w p : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
  Differentiable ℝ w ∧ Differentiable ℝ p ∧
  ∀ ξbar : ℝ,
    deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧
    ε ^ 2 * deriv v ξbar = (q ξbar + c * v ξbar) / (1 + κ - u ξbar) ∧
    deriv q ξbar = -ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) + δ₂ * v ξbar * w ξbar ∧
    deriv w ξbar = p ξbar ∧
    deriv p ξbar = c * p ξbar - δ₃ * (v ξbar - w ξbar)

theorem satisfiesFastFrontRescaled_iff (a κ δ₁ δ₂ δ₃ ρ ε c : ℝ) (u v q w p : ℝ → ℝ) :
    SatisfiesFastFrontRescaled a κ δ₁ δ₂ δ₃ ρ ε c u v q w p ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
      Differentiable ℝ w ∧ Differentiable ℝ p ∧
      ∀ ξbar : ℝ,
        deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧
        ε ^ 2 * deriv v ξbar = (q ξbar + c * v ξbar) / (1 + κ - u ξbar) ∧
        deriv q ξbar = -ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) + δ₂ * v ξbar * w ξbar ∧
        deriv w ξbar = p ξbar ∧
        deriv p ξbar = c * p ξbar - δ₃ * (v ξbar - w ξbar) := Iff.rfl

private lemma differentiable_comp_mul_left_iff {f : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) :
    Differentiable ℝ (fun ξ ↦ f (ε * ξ)) ↔ Differentiable ℝ f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp ((differentiable_const ε).mul differentiable_id)⟩
  have hcomp : f = (fun ξ ↦ f (ε * ξ)) ∘ (fun ξbar ↦ ε⁻¹ * ξbar) := by ext ξbar; simp [hε]
  rw [hcomp]
  exact hf.comp ((differentiable_const ε⁻¹).mul differentiable_id)

private lemma deriv_comp_mul_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) (ε ξ : ℝ) :
    deriv (fun t ↦ f (ε * t)) ξ = ε * deriv f (ε * ξ) := by
  have hlin : HasDerivAt (fun t ↦ ε * t) ε ξ := by simpa using (hasDerivAt_id ξ).const_mul ε
  exact ((hf (ε * ξ)).hasDerivAt.comp ξ hlin).deriv.trans (mul_comm _ _)

/-- For `ν = -1` and `ε > 0`, `SatisfiesFastSlowSystem` in `ξ` is equivalent to
`SatisfiesFastFrontRescaled` in `ξbar = ε * ξ`. -/
theorem satisfiesFastSlowSystem_negOne_iff_rescaled {a κ δ₁ δ₂ δ₃ ρ ε c : ℝ}
    {u v q w p : ℝ → ℝ} (hε : 0 < ε) :
    SatisfiesFastSlowSystem a κ δ₁ δ₂ δ₃ ρ ε (-1) c
        (fun ξ ↦ u (ε * ξ)) (fun ξ ↦ v (ε * ξ)) (fun ξ ↦ q (ε * ξ))
        (fun ξ ↦ w (ε * ξ)) (fun ξ ↦ p (ε * ξ)) ↔
      SatisfiesFastFrontRescaled a κ δ₁ δ₂ δ₃ ρ ε c u v q w p := by
  rw [satisfiesFastSlowSystem_iff, satisfiesFastFrontRescaled_iff]
  simp only [differentiable_comp_mul_left_iff hε.ne', _root_.zpow_neg_one, neg_add_cancel,
    zpow_zero, mul_one]
  constructor
  · rintro ⟨hu, hv, hq, hw, hp, hFS⟩
    refine ⟨hu, hv, hq, hw, hp, fun ξbar ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hFS (ε⁻¹ * ξbar)
    have harg : ε * (ε⁻¹ * ξbar) = ξbar := mul_inv_cancel_left₀ hε.ne' ξbar
    rw [deriv_comp_mul_left hu, harg] at h1
    rw [deriv_comp_mul_left hv, harg] at h2
    rw [deriv_comp_mul_left hq, harg] at h3
    rw [deriv_comp_mul_left hw, harg] at h4
    rw [deriv_comp_mul_left hp, harg] at h5
    refine ⟨?_, ?_, ?_, mul_left_cancel₀ hε.ne' h4, mul_left_cancel₀ hε.ne' h5⟩
    · field_simp [hε.ne'] at h1 ⊢; linarith
    · field_simp [hε.ne'] at h2 ⊢; linarith
    · field_simp [hε.ne'] at h3 ⊢; linarith
  · rintro ⟨hu, hv, hq, hw, hp, hR⟩
    refine ⟨hu, hv, hq, hw, hp, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hR (ε * ξ)
    rw [deriv_comp_mul_left hu, deriv_comp_mul_left hv, deriv_comp_mul_left hq,
      deriv_comp_mul_left hw, deriv_comp_mul_left hp]
    refine ⟨?_, ?_, ?_, by rw [h4], by rw [h5]⟩
    · field_simp [hε.ne'] at h1 ⊢; linarith
    · field_simp [hε.ne'] at h2 ⊢; linarith
    · field_simp [hε.ne'] at h3 ⊢; linarith

/-- Reduced three-component fast-front ODE on the attracting critical manifold `{v = -q / c}`
at `ε = 0` (Remark 2.1). -/
def SatisfiesFastFrontReducedODE (a δ₁ δ₂ δ₃ ρ c : ℝ) (u v w : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ w ∧ Differentiable ℝ (deriv w) ∧
  ∀ ξbar : ℝ,
    deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧
    c * deriv v ξbar = ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) - δ₂ * v ξbar * w ξbar ∧
    deriv (deriv w) ξbar - c * deriv w ξbar = -δ₃ * (v ξbar - w ξbar)

theorem satisfiesFastFrontReducedODE_iff (a δ₁ δ₂ δ₃ ρ c : ℝ) (u v w : ℝ → ℝ) :
    SatisfiesFastFrontReducedODE a δ₁ δ₂ δ₃ ρ c u v w ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ w ∧
      Differentiable ℝ (deriv w) ∧
      ∀ ξbar : ℝ,
        deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧
        c * deriv v ξbar = ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) - δ₂ * v ξbar * w ξbar ∧
        deriv (deriv w) ξbar - c * deriv w ξbar = -δ₃ * (v ξbar - w ξbar) := Iff.rfl

/-- At `ε = 0`, `SatisfiesFastFrontRescaled` reduces to the manifold `{v = -q / c, p = w'}`
governed by `SatisfiesFastFrontReducedODE`. -/
theorem satisfiesFastFrontRescaled_zero_iff_reduced {a κ δ₁ δ₂ δ₃ ρ c : ℝ}
    {u v q w p : ℝ → ℝ} (hc : c ≠ 0) (hreg : ∀ ξbar : ℝ, 1 + κ - u ξbar ≠ 0) :
    SatisfiesFastFrontRescaled a κ δ₁ δ₂ δ₃ ρ 0 c u v q w p ↔
      (∀ ξbar : ℝ, v ξbar = -q ξbar / c) ∧ (∀ ξbar : ℝ, p ξbar = deriv w ξbar) ∧
      SatisfiesFastFrontReducedODE a δ₁ δ₂ δ₃ ρ c u v w := by
  rw [satisfiesFastFrontRescaled_iff, satisfiesFastFrontReducedODE_iff]
  constructor
  · rintro ⟨hu, hv, hq, hw, hp, hR⟩
    have hvq : ∀ ξbar, v ξbar = -q ξbar / c := fun ξbar ↦ by
      have h2 := (hR ξbar).2.1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
      have hnum : q ξbar + c * v ξbar = 0 :=
        (div_eq_zero_iff.mp h2.symm).resolve_right (hreg ξbar)
      field_simp [hc]; linarith
    have hpw : ∀ ξbar, p ξbar = deriv w ξbar := fun ξbar ↦ (hR ξbar).2.2.2.1.symm
    have hpw_fun : p = deriv w := funext hpw
    have hq_fun : q = fun ξbar ↦ -c * v ξbar := funext fun ξbar ↦ by
      have h := hvq ξbar; field_simp [hc] at h; linarith
    refine ⟨hvq, hpw, hu, hv, hw, hpw_fun ▸ hp, fun ξbar ↦ ?_⟩
    obtain ⟨h1, _, h3, h4, h5⟩ := hR ξbar
    have hdq : deriv q ξbar = -c * deriv v ξbar := by
      rw [hq_fun]; exact ((hv ξbar).hasDerivAt.const_mul (-c)).deriv
    refine ⟨h1, by rw [hdq] at h3; linarith, ?_⟩
    rw [hpw_fun] at h5; rw [h5, h4, hpw_fun]; ring
  · rintro ⟨hvq, hpw, hu, hv, hw, hdw, hRed⟩
    have hq_fun : q = fun ξbar ↦ -c * v ξbar := funext fun ξbar ↦ by
      have h := hvq ξbar; field_simp [hc] at h; linarith
    have hpw_fun : p = deriv w := funext hpw
    refine ⟨hu, hv, hq_fun ▸ ((differentiable_const (-c)).mul hv), hw, hpw_fun ▸ hdw,
      fun ξbar ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hRed ξbar
    have hdq : deriv q ξbar = -c * deriv v ξbar := by
      rw [hq_fun]; exact ((hv ξbar).hasDerivAt.const_mul (-c)).deriv
    refine ⟨h1, by rw [hq_fun]; norm_num, by rw [hdq]; linarith, (hpw ξbar).symm, ?_⟩
    rw [hpw_fun]; linarith

end FastFrontRescaling

/-! ### 3. Section 2.1: Layer Problem, Critical Manifolds, and Normal Hyperbolicity -/

section LayerProblem

/-- Discriminant `(1 - a)^2 - 4 * δ₂ * w / ρ` for the nontrivial layer branches `v^±(w)`. -/
noncomputable def layerDisc (a δ₂ ρ w : ℝ) : ℝ := (1 - a) ^ 2 - 4 * δ₂ * w / ρ

@[simp, grind =]
theorem layerDisc_apply (a δ₂ ρ w : ℝ) :
    layerDisc a δ₂ ρ w = (1 - a) ^ 2 - 4 * δ₂ * w / ρ := rfl

/-- Upper nontrivial critical-manifold branch `v⁺(w)`. -/
noncomputable def vPlusBranch (a δ₂ ρ w : ℝ) : ℝ :=
  (1 + a + Real.sqrt (layerDisc a δ₂ ρ w)) / 2

@[simp, grind =]
theorem vPlusBranch_apply (a δ₂ ρ w : ℝ) :
    vPlusBranch a δ₂ ρ w = (1 + a + Real.sqrt (layerDisc a δ₂ ρ w)) / 2 := rfl

/-- Lower nontrivial critical-manifold branch `v⁻(w)`. -/
noncomputable def vMinusBranch (a δ₂ ρ w : ℝ) : ℝ :=
  (1 + a - Real.sqrt (layerDisc a δ₂ ρ w)) / 2

@[simp, grind =]
theorem vMinusBranch_apply (a δ₂ ρ w : ℝ) :
    vMinusBranch a δ₂ ρ w = (1 + a - Real.sqrt (layerDisc a δ₂ ρ w)) / 2 := rfl

theorem layerDisc_pos_of_lt {a δ₂ ρ w : ℝ} (hρ : 0 < ρ) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) :
    0 < layerDisc a δ₂ ρ w := by
  simp only [layerDisc_apply]; rw [sub_pos, div_lt_iff₀ hρ]; linarith

theorem layerDisc_nonneg_of_le {a δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hfold : 4 * δ₂ * w ≤ ρ * (1 - a) ^ 2) : 0 ≤ layerDisc a δ₂ ρ w := by
  simp only [layerDisc_apply]; rw [sub_nonneg, div_le_iff₀ hρ]; linarith

theorem vPlusBranch_add_vMinusBranch (a δ₂ ρ w : ℝ) :
    vPlusBranch a δ₂ ρ w + vMinusBranch a δ₂ ρ w = 1 + a := by
  simp only [vPlusBranch_apply, vMinusBranch_apply]; ring

theorem vPlusBranch_mul_vMinusBranch {a δ₂ ρ w : ℝ} (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    vPlusBranch a δ₂ ρ w * vMinusBranch a δ₂ ρ w = a + δ₂ * w / ρ := by
  have hsq : Real.sqrt (layerDisc a δ₂ ρ w) ^ 2 = layerDisc a δ₂ ρ w := Real.sq_sqrt hdisc
  rw [layerDisc_apply] at hsq
  simp only [vPlusBranch_apply, vMinusBranch_apply, layerDisc_apply]
  linear_combination -(1 / 4 : ℝ) * hsq

theorem vPlusBranch_sq_eq {a δ₂ ρ w : ℝ} (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    vPlusBranch a δ₂ ρ w ^ 2 - (1 + a) * vPlusBranch a δ₂ ρ w + (a + δ₂ * w / ρ) = 0 := by
  linear_combination vPlusBranch a δ₂ ρ w * (vPlusBranch_add_vMinusBranch a δ₂ ρ w) -
    vPlusBranch_mul_vMinusBranch hdisc

theorem vMinusBranch_sq_eq {a δ₂ ρ w : ℝ} (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    vMinusBranch a δ₂ ρ w ^ 2 - (1 + a) * vMinusBranch a δ₂ ρ w + (a + δ₂ * w / ρ) = 0 := by
  linear_combination vMinusBranch a δ₂ ρ w * (vPlusBranch_add_vMinusBranch a δ₂ ρ w) -
    vPlusBranch_mul_vMinusBranch hdisc

theorem layerCubic_eq_mul_branches {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) (v : ℝ) :
    -ρ * v * (1 - v) * (v - a) + δ₂ * v * w =
      ρ * v * (v - vMinusBranch a δ₂ ρ w) * (v - vPlusBranch a δ₂ ρ w) := by
  have hadd := vPlusBranch_add_vMinusBranch a δ₂ ρ w
  have hmul := vPlusBranch_mul_vMinusBranch hdisc
  calc
    -ρ * v * (1 - v) * (v - a) + δ₂ * v * w
      = ρ * v * (v ^ 2 - (1 + a) * v + (a + δ₂ * w / ρ)) := by field_simp [hρ]; ring
    _ = ρ * v * (v ^ 2 - (vPlusBranch a δ₂ ρ w + vMinusBranch a δ₂ ρ w) * v +
          vPlusBranch a δ₂ ρ w * vMinusBranch a δ₂ ρ w) := by rw [hadd, hmul]
    _ = ρ * v * (v - vMinusBranch a δ₂ ρ w) * (v - vPlusBranch a δ₂ ρ w) := by ring

theorem reactionG_vPlusBranch_eq_zero {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    reactionG a δ₂ ρ (vPlusBranch a δ₂ ρ w) w = 0 := by
  have hfac := layerCubic_eq_mul_branches hρ hdisc (vPlusBranch a δ₂ ρ w)
  simp only [reactionG_apply]; linarith

theorem reactionG_vMinusBranch_eq_zero {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    reactionG a δ₂ ρ (vMinusBranch a δ₂ ρ w) w = 0 := by
  have hfac := layerCubic_eq_mul_branches hρ hdisc (vMinusBranch a δ₂ ρ w)
  simp only [reactionG_apply]; linarith

theorem vMinusBranch_lt_mid_lt_vPlusBranch {a δ₂ ρ w : ℝ} (hdisc : 0 < layerDisc a δ₂ ρ w) :
    vMinusBranch a δ₂ ρ w < (1 + a) / 2 ∧ (1 + a) / 2 < vPlusBranch a δ₂ ρ w := by
  have hsq : 0 < Real.sqrt (layerDisc a δ₂ ρ w) := Real.sqrt_pos.mpr hdisc
  simp only [vMinusBranch_apply, vPlusBranch_apply]
  exact ⟨by linarith, by linarith⟩

theorem vPlusBranch_pos {a δ₂ ρ w : ℝ} (ha : -1 < a) : 0 < vPlusBranch a δ₂ ρ w := by
  simp only [vPlusBranch_apply]; linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ w)]

theorem vMinusBranch_pos {a δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) : 0 < vMinusBranch a δ₂ ρ w := by
  have hvp := vPlusBranch_pos (a := a) (δ₂ := δ₂) (ρ := ρ) (w := w) (by linarith)
  have hmul := vPlusBranch_mul_vMinusBranch hdisc
  have hrhs : 0 < a + δ₂ * w / ρ := by positivity
  nlinarith

theorem vPlusBranch_le_one {a δ₂ ρ w : ℝ} (ha : a < 1) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) : vPlusBranch a δ₂ ρ w ≤ 1 := by
  have hq := vPlusBranch_sq_eq hdisc
  have hfac : (1 - vPlusBranch a δ₂ ρ w) * (vPlusBranch a δ₂ ρ w - a) = δ₂ * w / ρ := by
    linear_combination -hq
  have hrhs : 0 ≤ δ₂ * w / ρ := by positivity
  have hmid : (1 + a) / 2 ≤ vPlusBranch a δ₂ ρ w := by
    simp only [vPlusBranch_apply]; linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ w)]
  nlinarith

theorem vPlusBranch_lt_one_of_pos {a δ₂ ρ w : ℝ} (ha : a < 1) (hρ : 0 < ρ) (hδ₂ : 0 < δ₂)
    (hw : 0 < w) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) : vPlusBranch a δ₂ ρ w < 1 := by
  have hq := vPlusBranch_sq_eq hdisc
  have hfac : (1 - vPlusBranch a δ₂ ρ w) * (vPlusBranch a δ₂ ρ w - a) = δ₂ * w / ρ := by
    linear_combination -hq
  have hrhs : 0 < δ₂ * w / ρ := by positivity
  have hmid : (1 + a) / 2 ≤ vPlusBranch a δ₂ ρ w := by
    simp only [vPlusBranch_apply]; linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ w)]
  nlinarith

theorem vPlusBranch_zero_acid {a δ₂ ρ w : ℝ} (ha : a ≤ 1) (hzero : δ₂ * w = 0) :
    vPlusBranch a δ₂ ρ w = 1 := by
  simp only [vPlusBranch_apply, layerDisc_apply]
  rw [show 4 * δ₂ * w / ρ = 0 by rw [mul_assoc, hzero, mul_zero, zero_div], sub_zero,
    Real.sqrt_sq (sub_nonneg.mpr ha)]
  ring

theorem vMinusBranch_zero_acid {a δ₂ ρ w : ℝ} (ha : a ≤ 1) (hzero : δ₂ * w = 0) :
    vMinusBranch a δ₂ ρ w = a := by
  simp only [vMinusBranch_apply, layerDisc_apply]
  rw [show 4 * δ₂ * w / ρ = 0 by rw [mul_assoc, hzero, mul_zero, zero_div], sub_zero,
    Real.sqrt_sq (sub_nonneg.mpr ha)]
  ring

theorem hasDerivAt_vPlusBranch {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 < layerDisc a δ₂ ρ w) :
    HasDerivAt (vPlusBranch a δ₂ ρ) (-δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ w))) w := by
  have hdisc_deriv : HasDerivAt (layerDisc a δ₂ ρ) (-(4 * δ₂ / ρ)) w := by
    have hfun : layerDisc a δ₂ ρ = fun s ↦ (1 - a) ^ 2 - (4 * δ₂ / ρ) * s := by
      ext s; simp only [layerDisc_apply]; ring
    rw [hfun]
    exact ((hasDerivAt_const w ((1 - a) ^ 2)).sub
      ((hasDerivAt_id w).const_mul (4 * δ₂ / ρ))).congr_deriv (by ring)
  have hsqrt := hdisc_deriv.sqrt hdisc.ne'
  have hsqrt_ne : Real.sqrt (layerDisc a δ₂ ρ w) ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  refine ((hsqrt.const_add (1 + a)).div_const 2).congr_deriv ?_
  field_simp [hρ, hsqrt_ne]; ring

theorem deriv_vPlusBranch {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 < layerDisc a δ₂ ρ w) :
    deriv (vPlusBranch a δ₂ ρ) w = -δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ w)) :=
  (hasDerivAt_vPlusBranch hρ hdisc).deriv

theorem strictAntiOn_vPlusBranch {a δ₂ ρ : ℝ} (hρ : 0 < ρ) (hδ₂ : 0 < δ₂) :
    StrictAntiOn (vPlusBranch a δ₂ ρ) {w : ℝ | 0 ≤ layerDisc a δ₂ ρ w} := by
  intro w₁ _ w₂ hw₂ hlt
  have hmul : 4 * δ₂ * w₁ / ρ < 4 * δ₂ * w₂ / ρ :=
    div_lt_div_of_pos_right (by nlinarith) hρ
  have hlt_disc : layerDisc a δ₂ ρ w₂ < layerDisc a δ₂ ρ w₁ := by
    simp only [layerDisc_apply]; linarith
  simp only [vPlusBranch_apply]
  linarith [Real.sqrt_lt_sqrt hw₂ hlt_disc]

theorem strictMonoOn_vMinusBranch {a δ₂ ρ : ℝ} (hρ : 0 < ρ) (hδ₂ : 0 < δ₂) :
    StrictMonoOn (vMinusBranch a δ₂ ρ) {w : ℝ | 0 ≤ layerDisc a δ₂ ρ w} := by
  intro w₁ _ w₂ hw₂ hlt
  have hmul : 4 * δ₂ * w₁ / ρ < 4 * δ₂ * w₂ / ρ :=
    div_lt_div_of_pos_right (by nlinarith) hρ
  have hlt_disc : layerDisc a δ₂ ρ w₂ < layerDisc a δ₂ ρ w₁ := by
    simp only [layerDisc_apply]; linarith
  simp only [vMinusBranch_apply]
  linarith [Real.sqrt_lt_sqrt hw₂ hlt_disc]

/-- Layer vector field `\eqref{eq:layer}` in `(u, v, q)` with slow variables `(w, p)` frozen. -/
noncomputable def layerVectorField (a κ δ₁ δ₂ ρ c w : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (u, v, q) := x
  ((u / c) * (1 - u - δ₁ * w), (q + c * v) / (1 + κ - u),
    -ρ * v * (1 - v) * (v - a) + δ₂ * v * w)

@[simp, grind =]
theorem layerVectorField_apply (a κ δ₁ δ₂ ρ c w u v q : ℝ) :
    layerVectorField a κ δ₁ δ₂ ρ c w (u, v, q) =
      ((u / c) * (1 - u - δ₁ * w), (q + c * v) / (1 + κ - u),
        -ρ * v * (1 - v) * (v - a) + δ₂ * v * w) := rfl

/-- Trajectory predicate for the 3-dimensional layer problem `\eqref{eq:layer}`. -/
def SatisfiesLayerODE (a κ δ₁ δ₂ ρ c w : ℝ) (u v q : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
  ∀ ξ : ℝ,
    deriv u ξ = (u ξ / c) * (1 - u ξ - δ₁ * w) ∧
    deriv v ξ = (q ξ + c * v ξ) / (1 + κ - u ξ) ∧
    deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w

theorem satisfiesLayerODE_iff (a κ δ₁ δ₂ ρ c w : ℝ) (u v q : ℝ → ℝ) :
    SatisfiesLayerODE a κ δ₁ δ₂ ρ c w u v q ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
      ∀ ξ : ℝ,
        deriv u ξ = (u ξ / c) * (1 - u ξ - δ₁ * w) ∧
        deriv v ξ = (q ξ + c * v ξ) / (1 + κ - u ξ) ∧
        deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w := Iff.rfl

/-- Planar `(v, q)` fast-front ODE with constant diffusivity `D`. -/
def SatisfiesPlanarVQODE (a δ₂ ρ D c w : ℝ) (v q : ℝ → ℝ) : Prop :=
  Differentiable ℝ v ∧ Differentiable ℝ q ∧
  ∀ ξ : ℝ,
    deriv v ξ = (q ξ + c * v ξ) / D ∧
    deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w

theorem satisfiesPlanarVQODE_iff (a δ₂ ρ D c w : ℝ) (v q : ℝ → ℝ) :
    SatisfiesPlanarVQODE a δ₂ ρ D c w v q ↔
      Differentiable ℝ v ∧ Differentiable ℝ q ∧
      ∀ ξ : ℝ,
        deriv v ξ = (q ξ + c * v ξ) / D ∧
        deriv q ξ = -ρ * v ξ * (1 - v ξ) * (v ξ - a) + δ₂ * v ξ * w := Iff.rfl

theorem satisfiesLayerODE_of_u_const_eq_sub {a κ δ₁ δ₂ ρ c w : ℝ} {v q : ℝ → ℝ}
    (hvq : SatisfiesPlanarVQODE a δ₂ ρ (κ + δ₁ * w) c w v q) :
    SatisfiesLayerODE a κ δ₁ δ₂ ρ c w (fun _ ↦ 1 - δ₁ * w) v q := by
  obtain ⟨hv, hq, hODE⟩ := hvq
  refine ⟨differentiable_const _, hv, hq, fun ξ ↦ ⟨by simp, ?_, (hODE ξ).2⟩⟩
  rw [show 1 + κ - (1 - δ₁ * w) = κ + δ₁ * w by ring]; exact (hODE ξ).1

theorem satisfiesLayerODE_of_u_zero {a κ δ₁ δ₂ ρ c w : ℝ} {v q : ℝ → ℝ}
    (hvq : SatisfiesPlanarVQODE a δ₂ ρ (1 + κ) c w v q) :
    SatisfiesLayerODE a κ δ₁ δ₂ ρ c w (fun _ ↦ 0) v q := by
  obtain ⟨hv, hq, hODE⟩ := hvq
  refine ⟨differentiable_const _, hv, hq, fun ξ ↦ ⟨by simp, ?_, (hODE ξ).2⟩⟩
  rw [sub_zero]; exact (hODE ξ).1

/-- Critical manifold branch `M₀⁰ = {(u, v, q, w, p) | u = v = q = 0}`. -/
def InM0Zero (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop := x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0

/-- Critical manifold branch `M₀⁺ = {(u, v, q, w, p) | u = 0, v = v⁺(w), q = -c v⁺(w)}`. -/
def InM0Plus (a δ₂ ρ c : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  x.1 = 0 ∧ x.2.1 = vPlusBranch a δ₂ ρ x.2.2.2.1 ∧ x.2.2.1 = -c * vPlusBranch a δ₂ ρ x.2.2.2.1

/-- Critical manifold branch `M₀⁻ = {(u, v, q, w, p) | u = 0, v = v⁻(w), q = -c v⁻(w)}`. -/
def InM0Minus (a δ₂ ρ c : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  x.1 = 0 ∧ x.2.1 = vMinusBranch a δ₂ ρ x.2.2.2.1 ∧ x.2.2.1 = -c * vMinusBranch a δ₂ ρ x.2.2.2.1

/-- Critical manifold branch `M₁⁰ = {(u, v, q, w, p) | u = 1 - δ₁ w, v = q = 0}`. -/
def InM1Zero (δ₁ : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  x.1 = 1 - δ₁ * x.2.2.2.1 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0

/-- Critical manifold branch `M₁⁺ = {(u, v, q, w, p) | u = 1 - δ₁ w, v = v⁺(w), q = -c v⁺(w)}`. -/
def InM1Plus (a δ₁ δ₂ ρ c : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  x.1 = 1 - δ₁ * x.2.2.2.1 ∧ x.2.1 = vPlusBranch a δ₂ ρ x.2.2.2.1 ∧
  x.2.2.1 = -c * vPlusBranch a δ₂ ρ x.2.2.2.1

/-- Critical manifold branch `M₁⁻ = {(u, v, q, w, p) | u = 1 - δ₁ w, v = v⁻(w), q = -c v⁻(w)}`. -/
def InM1Minus (a δ₁ δ₂ ρ c : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  x.1 = 1 - δ₁ * x.2.2.2.1 ∧ x.2.1 = vMinusBranch a δ₂ ρ x.2.2.2.1 ∧
  x.2.2.1 = -c * vMinusBranch a δ₂ ρ x.2.2.2.1

@[simp, grind =]
theorem inM0Zero_iff (u v q w p : ℝ) : InM0Zero (u, v, q, w, p) ↔ u = 0 ∧ v = 0 ∧ q = 0 := Iff.rfl

@[simp, grind =]
theorem inM0Plus_iff (a δ₂ ρ c u v q w p : ℝ) :
    InM0Plus a δ₂ ρ c (u, v, q, w, p) ↔
      u = 0 ∧ v = vPlusBranch a δ₂ ρ w ∧ q = -c * vPlusBranch a δ₂ ρ w := Iff.rfl

@[simp, grind =]
theorem inM0Minus_iff (a δ₂ ρ c u v q w p : ℝ) :
    InM0Minus a δ₂ ρ c (u, v, q, w, p) ↔
      u = 0 ∧ v = vMinusBranch a δ₂ ρ w ∧ q = -c * vMinusBranch a δ₂ ρ w := Iff.rfl

@[simp, grind =]
theorem inM1Zero_iff (δ₁ u v q w p : ℝ) :
    InM1Zero δ₁ (u, v, q, w, p) ↔ u = 1 - δ₁ * w ∧ v = 0 ∧ q = 0 := Iff.rfl

@[simp, grind =]
theorem inM1Plus_iff (a δ₁ δ₂ ρ c u v q w p : ℝ) :
    InM1Plus a δ₁ δ₂ ρ c (u, v, q, w, p) ↔
      u = 1 - δ₁ * w ∧ v = vPlusBranch a δ₂ ρ w ∧ q = -c * vPlusBranch a δ₂ ρ w := Iff.rfl

@[simp, grind =]
theorem inM1Minus_iff (a δ₁ δ₂ ρ c u v q w p : ℝ) :
    InM1Minus a δ₁ δ₂ ρ c (u, v, q, w, p) ↔
      u = 1 - δ₁ * w ∧ v = vMinusBranch a δ₂ ρ w ∧ q = -c * vMinusBranch a δ₂ ρ w := Iff.rfl

private lemma layerVectorField_zero_of_branch {a κ δ₁ δ₂ ρ c w u v : ℝ}
    (hu : u = 0 ∨ u = 1 - δ₁ * w) (hG : reactionG a δ₂ ρ v w = 0) :
    layerVectorField a κ δ₁ δ₂ ρ c w (u, v, -c * v) = 0 := by
  rw [layerVectorField_apply]
  simp only [reactionG_apply] at hG
  have h1 : (u / c) * (1 - u - δ₁ * w) = 0 := by rcases hu with rfl | rfl <;> ring
  have h2 : (-c * v + c * v) / (1 + κ - u) = 0 := by ring
  have h3 : -ρ * v * (1 - v) * (v - a) + δ₂ * v * w = 0 := by linarith
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Characterization of equilibria of `layerVectorField` as points on the six critical-manifold
branches `M₀⁰, M₁⁰, M₀^±, M₁^±`. -/
theorem layerVectorField_eq_zero_iff {a κ δ₁ δ₂ ρ c w u v q : ℝ} (p : ℝ)
    (hc : c ≠ 0) (hρ : ρ ≠ 0) (hreg : 1 + κ - u ≠ 0) :
    layerVectorField a κ δ₁ δ₂ ρ c w (u, v, q) = 0 ↔
      InM0Zero (u, v, q, w, p) ∨ InM1Zero δ₁ (u, v, q, w, p) ∨
      (0 ≤ layerDisc a δ₂ ρ w ∧
        (InM0Plus a δ₂ ρ c (u, v, q, w, p) ∨ InM0Minus a δ₂ ρ c (u, v, q, w, p) ∨
         InM1Plus a δ₁ δ₂ ρ c (u, v, q, w, p) ∨ InM1Minus a δ₁ δ₂ ρ c (u, v, q, w, p))) := by
  constructor
  · intro h
    simp only [layerVectorField_apply, Prod.mk_eq_zero] at h
    rcases h with ⟨h1, h2, h3⟩
    have hq : q = -c * v := by linarith [(div_eq_zero_iff.mp h2).resolve_right hreg]
    subst hq
    have hu : u = 0 ∨ u = 1 - δ₁ * w := by
      rcases mul_eq_zero.mp h1 with hu0 | hu1
      · exact Or.inl ((div_eq_zero_iff.mp hu0).resolve_right hc)
      · exact Or.inr (by linarith)
    have hv_fac : v * (v ^ 2 - (1 + a) * v + (a + δ₂ * w / ρ)) = 0 :=
      (mul_eq_zero.mp (by rw [show ρ * (v * (v ^ 2 - (1 + a) * v + (a + δ₂ * w / ρ))) =
        -ρ * v * (1 - v) * (v - a) + δ₂ * v * w by field_simp [hρ]; ring]; exact h3)).resolve_left
        hρ
    rcases mul_eq_zero.mp hv_fac with rfl | hquad
    · rcases hu with rfl | rfl <;> [exact Or.inl (by simp); exact Or.inr (Or.inl (by simp))]
    · have hdisc_eq : (2 * v - (1 + a)) ^ 2 = layerDisc a δ₂ ρ w := by
        simp only [layerDisc_apply]; linear_combination 4 * hquad
      have hdisc : 0 ≤ layerDisc a δ₂ ρ w := by rw [← hdisc_eq]; exact sq_nonneg _
      have hsq : (2 * v - (1 + a)) ^ 2 = Real.sqrt (layerDisc a δ₂ ρ w) ^ 2 := by
        rw [hdisc_eq, Real.sq_sqrt hdisc]
      have hv_root : v = vPlusBranch a δ₂ ρ w ∨ v = vMinusBranch a δ₂ ρ w := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
        · left; simp only [vPlusBranch_apply]; linarith
        · right; simp only [vMinusBranch_apply]; linarith
      right; right; refine ⟨hdisc, ?_⟩
      rcases hu with rfl | rfl <;> rcases hv_root with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inr (Or.inr (by simp)))
  · rintro (h | h | ⟨hdisc, h | h | h | h⟩)
    · simp only [inM0Zero_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩; simp
    · simp only [inM1Zero_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩; simp
    · simp only [inM0Plus_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact layerVectorField_zero_of_branch (Or.inl rfl) (reactionG_vPlusBranch_eq_zero hρ hdisc)
    · simp only [inM0Minus_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact layerVectorField_zero_of_branch (Or.inl rfl) (reactionG_vMinusBranch_eq_zero hρ hdisc)
    · simp only [inM1Plus_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact layerVectorField_zero_of_branch (Or.inr rfl) (reactionG_vPlusBranch_eq_zero hρ hdisc)
    · simp only [inM1Minus_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact layerVectorField_zero_of_branch (Or.inr rfl) (reactionG_vMinusBranch_eq_zero hρ hdisc)

/-- Layer Jacobian matrix of `\eqref{eq:layer}` at `(u, v, q)` (with corrected `(2, 1)` entry
`ρ * (3 * v^2 - 2 * (1 + a) * v + a) + δ₂ * w`). -/
noncomputable def layerJacobian (a κ δ₁ δ₂ ρ c w u v q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 - 2 * u - δ₁ * w) / c
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => (q + c * v) / (1 + κ - u) ^ 2
    | 1, 1 => c / (1 + κ - u)
    | 1, 2 => 1 / (1 + κ - u)
    | 2, 0 => 0
    | 2, 1 => ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w
    | 2, 2 => 0

/-- Lower-right `2 × 2` `(v, q)` block of `layerJacobian`. -/
noncomputable def layerVQBlock (a κ δ₂ ρ c w u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c / (1 + κ - u)
    | 0, 1 => 1 / (1 + κ - u)
    | 1, 0 => ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w
    | 1, 1 => 0

/-- Continuous linear map on `ℝ × ℝ × ℝ` representing `layerJacobian`. -/
noncomputable def layerJacobianCLM (a κ δ₁ δ₂ ρ c w u v q : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let projU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let projV : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projQ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (((1 - 2 * u - δ₁ * w) / c) • projU).prod
    (((((q + c * v) / (1 + κ - u) ^ 2) • projU + (c / (1 + κ - u)) • projV +
      (1 / (1 + κ - u)) • projQ)).prod
      ((ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w) • projV))

theorem layerJacobianCLM_mulVec (a κ δ₁ δ₂ ρ c w u v q du dv dq : ℝ) :
    let res := layerJacobianCLM a κ δ₁ δ₂ ρ c w u v q (du, dv, dq)
    ![res.1, res.2.1, res.2.2] =
      (layerJacobian a κ δ₁ δ₂ ρ c w u v q).mulVec ![du, dv, dq] := by
  ext i
  fin_cases i <;>
    simp [layerJacobianCLM, layerJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact Fréchet derivative of `layerVectorField` at `(u, v, q)` whenever `1 + κ - u ≠ 0`. -/
theorem hasFDerivAt_layerVectorField {a κ δ₁ δ₂ ρ c w u v q : ℝ} (hreg : 1 + κ - u ≠ 0) :
    HasFDerivAt (layerVectorField a κ δ₁ δ₂ ρ c w)
      (layerJacobianCLM a κ δ₁ δ₂ ρ c w u v q) (u, v, q) := by
  let projU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let projV : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projQ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hU : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) projU (u, v, q) := hasFDerivAt_fst
  have hSnd : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      (u, v, q) := hasFDerivAt_snd
  have hV : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) projV (u, v, q) := hSnd.fst
  have hQ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) projQ (u, v, q) := hSnd.snd
  have h0 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (x.1 / c) * (1 - x.1 - δ₁ * w))
      (((1 - 2 * u - δ₁ * w) / c) • projU) (u, v, q) := by
    have hg0 : HasDerivAt (fun t : ℝ ↦ ((1 - δ₁ * w) / c) * t - (1 / c) * t ^ 2)
        ((1 - 2 * u - δ₁ * w) / c) u :=
      (((hasDerivAt_id' u).const_mul ((1 - δ₁ * w) / c)).sub
        ((hasDerivAt_pow 2 u).const_mul (1 / c))).congr_deriv (by ring)
    rw [show (fun x : ℝ × ℝ × ℝ ↦ (x.1 / c) * (1 - x.1 - δ₁ * w)) =
        fun x ↦ ((1 - δ₁ * w) / c) * x.1 - (1 / c) * x.1 ^ 2 by ext x; ring]
    exact hg0.comp_hasFDerivAt (u, v, q) hU
  have hnum : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2 + c * x.2.1)
      (projQ + c • projV) (u, v, q) := hQ.add (hV.const_mul c)
  have hinv : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (1 + κ - x.1)⁻¹)
      ((1 / (1 + κ - u) ^ 2) • projU) (u, v, q) := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + κ - t) (-1) u :=
      ((hasDerivAt_const u (1 + κ)).sub (hasDerivAt_id' u)).congr_deriv (by norm_num)
    have hginv : HasDerivAt (fun t : ℝ ↦ (1 + κ - t)⁻¹) (1 / (1 + κ - u) ^ 2) u :=
      (hd.inv hreg).congr_deriv (by ring)
    change HasFDerivAt ((fun t : ℝ ↦ (1 + κ - t)⁻¹) ∘ fun x : ℝ × ℝ × ℝ ↦ x.1) _ (u, v, q)
    exact hginv.comp_hasFDerivAt (u, v, q) hU
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (x.2.2 + c * x.2.1) / (1 + κ - x.1))
      (((q + c * v) / (1 + κ - u) ^ 2) • projU + (c / (1 + κ - u)) • projV +
        (1 / (1 + κ - u)) • projQ) (u, v, q) := by
    refine ((hnum.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨du, dv, dq⟩
    simp [projU, projV, projQ]; field_simp [hreg]; ring
  have h2 : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ -ρ * x.2.1 * (1 - x.2.1) * (x.2.1 - a) + δ₂ * x.2.1 * w)
      ((ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w) • projV) (u, v, q) := by
    have hg2 : HasDerivAt
        (fun t : ℝ ↦ ρ * t ^ 3 - ρ * (1 + a) * t ^ 2 + (ρ * a + δ₂ * w) * t)
        (ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w) v :=
      ((((hasDerivAt_pow 3 v).const_mul ρ).sub
        ((hasDerivAt_pow 2 v).const_mul (ρ * (1 + a)))).add
        ((hasDerivAt_id' v).const_mul (ρ * a + δ₂ * w))).congr_deriv (by ring)
    rw [show (fun x : ℝ × ℝ × ℝ ↦ -ρ * x.2.1 * (1 - x.2.1) * (x.2.1 - a) + δ₂ * x.2.1 * w) =
        fun x ↦ ρ * x.2.1 ^ 3 - ρ * (1 + a) * x.2.1 ^ 2 + (ρ * a + δ₂ * w) * x.2.1 by
      ext x; ring]
    exact hg2.comp_hasFDerivAt (u, v, q) hV
  exact h0.prodMk (h1.prodMk h2)

theorem layerJacobian_charpoly (a κ δ₁ δ₂ ρ c w u v q : ℝ) :
    (layerJacobian a κ δ₁ δ₂ ρ c w u v q).charpoly =
      (X - C ((1 - 2 * u - δ₁ * w) / c)) * (layerVQBlock a κ δ₂ ρ c w u v).charpoly := by
  let M := layerJacobian a κ δ₁ δ₂ ρ c w u v q
  let B := layerVQBlock a κ δ₂ ρ c w u v
  have htrM : M.trace = (1 - 2 * u - δ₁ * w) / c + B.trace := by
    rw [Matrix.trace_fin_three, Matrix.trace_fin_two]; simp [M, B, layerJacobian, layerVQBlock]
  have hm2M : M.principalMinorSum 2 = ((1 - 2 * u - δ₁ * w) / c) * B.trace + B.det := by
    rw [Matrix.principalMinorSum_two_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [M, B, layerJacobian, layerVQBlock]
  have hdetM : M.det = ((1 - 2 * u - δ₁ * w) / c) * B.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [M, B, layerJacobian, layerVQBlock]; ring
  rw [Matrix.charpoly_fin_three M, Matrix.charpoly_fin_two B, htrM, hm2M, hdetM]
  simp only [map_add, map_mul]; ring

theorem layerJacobian_u_eig_M0_ne_zero {δ₁ c w : ℝ} (hc : c ≠ 0) (hw : δ₁ * w ≠ 1) :
    (1 - 2 * (0 : ℝ) - δ₁ * w) / c ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr fun h ↦ hw (by linarith)) hc

theorem layerJacobian_u_eig_M1_ne_zero {δ₁ c w : ℝ} (hc : c ≠ 0) (hw : δ₁ * w ≠ 1) :
    (1 - 2 * (1 - δ₁ * w) - δ₁ * w) / c ≠ 0 :=
  div_ne_zero (fun h ↦ hw (by linarith)) hc

theorem layerVQBlock_trace_eq (a κ δ₂ ρ c w u v : ℝ) :
    (layerVQBlock a κ δ₂ ρ c w u v).trace = c / (1 + κ - u) := by
  rw [Matrix.trace_fin_two]; simp [layerVQBlock]

theorem layerVQBlock_det_eq (a κ δ₂ ρ c w u v : ℝ) :
    (layerVQBlock a κ δ₂ ρ c w u v).det = reactionGv a δ₂ ρ v w / (1 + κ - u) := by
  rw [Matrix.det_fin_two]; simp only [layerVQBlock, Matrix.of_apply, reactionGv_apply]; ring

private lemma reactionGv_at_vPlusBranch {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    reactionGv a δ₂ ρ (vPlusBranch a δ₂ ρ w) w =
      -(ρ * vPlusBranch a δ₂ ρ w * Real.sqrt (layerDisc a δ₂ ρ w)) := by
  have hq := vPlusBranch_sq_eq hdisc
  have hq' : ρ * vPlusBranch a δ₂ ρ w ^ 2 - ρ * (1 + a) * vPlusBranch a δ₂ ρ w +
      (ρ * a + δ₂ * w) = 0 := by field_simp [hρ] at hq; linarith
  have h2 : 2 * vPlusBranch a δ₂ ρ w - (1 + a) = Real.sqrt (layerDisc a δ₂ ρ w) := by
    simp only [vPlusBranch_apply]; ring
  simp only [reactionGv_apply]
  linear_combination -1 * hq' - ρ * vPlusBranch a δ₂ ρ w * h2

private lemma reactionGv_at_vMinusBranch {a δ₂ ρ w : ℝ} (hρ : ρ ≠ 0)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    reactionGv a δ₂ ρ (vMinusBranch a δ₂ ρ w) w =
      ρ * vMinusBranch a δ₂ ρ w * Real.sqrt (layerDisc a δ₂ ρ w) := by
  have hq := vMinusBranch_sq_eq hdisc
  have hq' : ρ * vMinusBranch a δ₂ ρ w ^ 2 - ρ * (1 + a) * vMinusBranch a δ₂ ρ w +
      (ρ * a + δ₂ * w) = 0 := by field_simp [hρ] at hq; linarith
  have h2 : 2 * vMinusBranch a δ₂ ρ w - (1 + a) = -Real.sqrt (layerDisc a δ₂ ρ w) := by
    simp only [vMinusBranch_apply]; ring
  simp only [reactionGv_apply]
  linear_combination -1 * hq' - ρ * vMinusBranch a δ₂ ρ w * h2

/-- Away from the fold curve, `layerVQBlock` on `M₀⁰` or `M₁⁰` (`v = 0`) has negative
determinant, hence is a planar saddle with a strictly positive real eigenvalue. -/
theorem layerVQBlock_saddle_zero {a κ δ₂ ρ c w u : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hreg : 0 < 1 + κ - u) :
    (layerVQBlock a κ δ₂ ρ c w u 0).det < 0 ∧
      (∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot
        (layerVQBlock a κ δ₂ ρ c w u 0 0 0) (layerVQBlock a κ δ₂ ρ c w u 0 0 1)
        (layerVQBlock a κ δ₂ ρ c w u 0 1 0) (layerVQBlock a κ δ₂ ρ c w u 0 1 1) μ) := by
  have hGv : reactionGv a δ₂ ρ 0 w < 0 := by
    simp only [reactionGv_apply]; nlinarith [mul_pos hρ ha, mul_nonneg hδ₂ hw]
  have hdet : (layerVQBlock a κ δ₂ ρ c w u 0).det < 0 := by
    rw [layerVQBlock_det_eq]; exact div_neg_of_neg_of_pos hGv hreg
  refine ⟨hdet, ODE.exists_pos_of_isPlanarCharRoot_of_det_neg ?_⟩
  simpa [Matrix.det_fin_two] using hdet

/-- Away from the fold curve `4 * δ₂ * w = ρ * (1 - a)²`, `layerVQBlock` on `M₀⁺` or `M₁⁺`
(`v = v⁺(w)`) has negative determinant, hence is a planar saddle. -/
theorem layerVQBlock_saddle_plus {a κ δ₂ ρ c w u : ℝ} (ha : -1 < a) (hρ : 0 < ρ)
    (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hreg : 0 < 1 + κ - u) :
    (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w)).det < 0 ∧
      (∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot
        (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w) 0 0)
        (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w) 0 1)
        (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w) 1 0)
        (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w) 1 1) μ) := by
  have hdisc := layerDisc_pos_of_lt hρ hfold
  have hvp := vPlusBranch_pos (a := a) (δ₂ := δ₂) (ρ := ρ) (w := w) ha
  have hsqrt : 0 < Real.sqrt (layerDisc a δ₂ ρ w) := Real.sqrt_pos.mpr hdisc
  have hGv : reactionGv a δ₂ ρ (vPlusBranch a δ₂ ρ w) w < 0 := by
    rw [reactionGv_at_vPlusBranch hρ.ne' hdisc.le]
    exact neg_lt_zero.mpr (mul_pos (mul_pos hρ hvp) hsqrt)
  have hdet : (layerVQBlock a κ δ₂ ρ c w u (vPlusBranch a δ₂ ρ w)).det < 0 := by
    rw [layerVQBlock_det_eq]; exact div_neg_of_neg_of_pos hGv hreg
  refine ⟨hdet, ODE.exists_pos_of_isPlanarCharRoot_of_det_neg ?_⟩
  simpa [Matrix.det_fin_two] using hdet

/-- On `M₀⁻` or `M₁⁻` (`v = v⁻(w)`), away from the fold curve `layerVQBlock` has positive
determinant: center when `c = 0`, `IsHurwitzStable` when `c < 0`, repelling when `c > 0`. -/
theorem layerVQBlock_minus_trichotomy {a κ δ₂ ρ c w u : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hreg : 0 < 1 + κ - u) :
    0 < (layerVQBlock a κ δ₂ ρ c w u (vMinusBranch a δ₂ ρ w)).det ∧
    (c = 0 → (layerVQBlock a κ δ₂ ρ c w u (vMinusBranch a δ₂ ρ w)).trace = 0) ∧
    (c < 0 → (layerVQBlock a κ δ₂ ρ c w u (vMinusBranch a δ₂ ρ w)).IsHurwitzStable) ∧
    (0 < c → (-(layerVQBlock a κ δ₂ ρ c w u (vMinusBranch a δ₂ ρ w))).IsHurwitzStable) := by
  have hdisc := layerDisc_pos_of_lt hρ hfold
  have hvm := vMinusBranch_pos ha hρ hδ₂ hw hdisc.le
  have hsqrt : 0 < Real.sqrt (layerDisc a δ₂ ρ w) := Real.sqrt_pos.mpr hdisc
  have hGv : 0 < reactionGv a δ₂ ρ (vMinusBranch a δ₂ ρ w) w := by
    rw [reactionGv_at_vMinusBranch hρ.ne' hdisc.le]; positivity
  have hdet : 0 < (layerVQBlock a κ δ₂ ρ c w u (vMinusBranch a δ₂ ρ w)).det := by
    rw [layerVQBlock_det_eq]; exact div_pos hGv hreg
  refine ⟨hdet, fun hc0 ↦ by rw [layerVQBlock_trace_eq, hc0, zero_div], fun hcneg ↦ ?_,
    fun hcpos ↦ ?_⟩
  · rw [Matrix.isHurwitzStable_fin_two_iff, layerVQBlock_trace_eq]
    exact ⟨div_neg_of_neg_of_pos hcneg hreg, hdet⟩
  · rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin,
      even_two.neg_one_pow, one_mul, layerVQBlock_trace_eq]
    exact ⟨neg_lt_zero.mpr (div_pos hcpos hreg), hdet⟩

end LayerProblem

/-! ### 4. Explicit Fast Heteroclinic Orbits `(v₁, q₁)` and `(v₀, q₀)` -/

section ExplicitFastFronts

/-- Explicit heteroclinic `v`-profile connecting `0` to `v⁺(w)` in the planar `(v, q)` layer
subsystem with diffusivity `D` (`D = κ + δ₁ w` for `v₁`, `D = 1 + κ` for `v₀`). -/
noncomputable def fastFrontProfile (a δ₂ ρ D w ξ : ℝ) : ℝ :=
  (vPlusBranch a δ₂ ρ w / 2) *
    (1 + Real.tanh ((vPlusBranch a δ₂ ρ w / 2) * Real.sqrt (ρ / (2 * D)) * ξ))

@[simp, grind =]
theorem fastFrontProfile_apply (a δ₂ ρ D w ξ : ℝ) :
    fastFrontProfile a δ₂ ρ D w ξ =
      (vPlusBranch a δ₂ ρ w / 2) *
        (1 + Real.tanh ((vPlusBranch a δ₂ ρ w / 2) * Real.sqrt (ρ / (2 * D)) * ξ)) := rfl

/-- Exact wave speed `c = √(2 ρ D) * (v⁺(w) / 2 - v⁻(w))` of the fast heteroclinic layer front
(correcting the missing factor of `ρ` in the paper's `c₁(w)` and `c₀(w)` expressions). -/
noncomputable def fastFrontSpeed (a δ₂ ρ D w : ℝ) : ℝ :=
  Real.sqrt (2 * ρ * D) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w)

@[simp, grind =]
theorem fastFrontSpeed_apply (a δ₂ ρ D w : ℝ) :
    fastFrontSpeed a δ₂ ρ D w =
      Real.sqrt (2 * ρ * D) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w) := rfl

/-- Companion `q`-component `q = D v' - c v` of the fast heteroclinic layer front. -/
noncomputable def fastFrontQ (a δ₂ ρ D w ξ : ℝ) : ℝ :=
  D * deriv (fastFrontProfile a δ₂ ρ D w) ξ -
    fastFrontSpeed a δ₂ ρ D w * fastFrontProfile a δ₂ ρ D w ξ

@[simp, grind =]
theorem fastFrontQ_apply (a δ₂ ρ D w ξ : ℝ) :
    fastFrontQ a δ₂ ρ D w ξ =
      D * deriv (fastFrontProfile a δ₂ ρ D w) ξ -
        fastFrontSpeed a δ₂ ρ D w * fastFrontProfile a δ₂ ρ D w ξ := rfl

/-- Link between `fastFrontProfile` and `ODE.huxleyWave`. -/
theorem fastFrontProfile_eq_huxleyWave {a δ₂ ρ D w : ℝ} (hD : 0 < D) (ξ : ℝ) :
    fastFrontProfile a δ₂ ρ D w ξ =
      vPlusBranch a δ₂ ρ w * ODE.huxleyWave (vPlusBranch a δ₂ ρ w * Real.sqrt (ρ / D) * ξ) := by
  set V := vPlusBranch a δ₂ ρ w
  set s := (V / 2) * Real.sqrt (ρ / (2 * D)) * ξ
  have h1 : (1 + Real.tanh s) / 2 = (1 + Real.exp (-2 * s))⁻¹ := by
    rw [Real.one_add_tanh s, Real.cosh_eq s]
    have hsum : Real.exp s + Real.exp (-s) = Real.exp s * (1 + Real.exp (-2 * s)) := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 1; ring_nf
    rw [hsum]; field_simp [(Real.exp_pos s).ne']
  have harg : -(V * Real.sqrt (ρ / D) * ξ) / Real.sqrt 2 = -2 * s := by
    have h2 : Real.sqrt 2 * Real.sqrt (ρ / (2 * D)) = Real.sqrt (ρ / D) := by
      rw [← Real.sqrt_mul two_pos.le]; congr 1; field_simp [hD.ne']
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [← h2]; simp only [s]; field_simp [h2ne]
  simp only [fastFrontProfile_apply, ODE.huxleyWave_apply]
  rw [harg, ← h1]; ring

theorem contDiff_fastFrontProfile (a δ₂ ρ D w : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fastFrontProfile a δ₂ ρ D w) :=
  contDiff_const.mul (contDiff_const.add
    (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)))

theorem hasDerivAt_fastFrontProfile (a δ₂ ρ D w ξ : ℝ) :
    HasDerivAt (fastFrontProfile a δ₂ ρ D w)
      (Real.sqrt (ρ / (2 * D)) * fastFrontProfile a δ₂ ρ D w ξ *
        (vPlusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w ξ)) ξ := by
  set V := vPlusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D))
  set k := (V / 2) * r
  have hk : HasDerivAt (fun x ↦ k * x) k ξ := by simpa using (hasDerivAt_id ξ).const_mul k
  have hth : HasDerivAt (fun x ↦ Real.tanh (k * x)) (k * (1 / Real.cosh (k * ξ) ^ 2)) ξ :=
    ((Real.hasDerivAt_tanh (k * ξ)).comp ξ hk).congr_deriv (mul_comm _ _)
  refine ((hth.const_add 1).const_mul (V / 2)).congr_deriv ?_
  rw [← Real.one_sub_tanh_sq (k * ξ)]
  simp only [fastFrontProfile_apply]
  change (V / 2) * (k * (1 - Real.tanh (k * ξ) ^ 2)) = _
  simp only [k]; ring

theorem deriv_fastFrontProfile (a δ₂ ρ D w ξ : ℝ) :
    deriv (fastFrontProfile a δ₂ ρ D w) ξ =
      Real.sqrt (ρ / (2 * D)) * fastFrontProfile a δ₂ ρ D w ξ *
        (vPlusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w ξ) :=
  (hasDerivAt_fastFrontProfile a δ₂ ρ D w ξ).deriv

private lemma tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < 1 - Real.tanh x ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  exact ⟨by nlinarith, by nlinarith⟩

theorem fastFrontProfile_mem_Ioo {a δ₂ ρ D w : ℝ} (hV : 0 < vPlusBranch a δ₂ ρ w) (ξ : ℝ) :
    fastFrontProfile a δ₂ ρ D w ξ ∈ Ioo 0 (vPlusBranch a δ₂ ρ w) := by
  have ht := tanh_mem_Ioo ((vPlusBranch a δ₂ ρ w / 2) * Real.sqrt (ρ / (2 * D)) * ξ)
  simp only [fastFrontProfile_apply, mem_Ioo]
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem deriv_fastFrontProfile_pos {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) (ξ : ℝ) :
    0 < deriv (fastFrontProfile a δ₂ ρ D w) ξ := by
  rw [deriv_fastFrontProfile]
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV ξ
  have hr : 0 < Real.sqrt (ρ / (2 * D)) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (mul_pos hr hm.1) (sub_pos.mpr hm.2)

theorem fastFrontQ_eq (a δ₂ ρ D w ξ : ℝ) :
    fastFrontQ a δ₂ ρ D w ξ =
      D * Real.sqrt (ρ / (2 * D)) * fastFrontProfile a δ₂ ρ D w ξ *
        (vPlusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w ξ) -
      fastFrontSpeed a δ₂ ρ D w * fastFrontProfile a δ₂ ρ D w ξ := by
  rw [fastFrontQ_apply, deriv_fastFrontProfile]; ring

theorem hasDerivAt_fastFrontQ {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) (ξ : ℝ) :
    HasDerivAt (fastFrontQ a δ₂ ρ D w)
      (-ρ * fastFrontProfile a δ₂ ρ D w ξ * (1 - fastFrontProfile a δ₂ ρ D w ξ) *
        (fastFrontProfile a δ₂ ρ D w ξ - a) + δ₂ * fastFrontProfile a δ₂ ρ D w ξ * w) ξ := by
  set Vp := vPlusBranch a δ₂ ρ w
  set Vm := vMinusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D))
  set v := fastFrontProfile a δ₂ ρ D w
  set c := fastFrontSpeed a δ₂ ρ D w
  rw [show fastFrontQ a δ₂ ρ D w = fun s ↦ (D * r * Vp - c) * v s - (D * r) * v s ^ 2 by
    ext s; rw [fastFrontQ_eq]; ring]
  have hv := hasDerivAt_fastFrontProfile a δ₂ ρ D w ξ
  have h2 := ((hv.pow 2).const_mul (D * r)).congr_deriv
    (by ring : (D * r) * (2 * v ξ ^ 1 * (r * v ξ * (Vp - v ξ))) =
      (D * r) * (2 * v ξ * (r * v ξ * (Vp - v ξ))))
  refine ((hv.const_mul (D * r * Vp - c)).sub h2).congr_deriv ?_
  have hr_sq : r ^ 2 = ρ / (2 * D) := Real.sq_sqrt (by positivity)
  have hcr : c * r = ρ * (Vp / 2 - Vm) := by
    have hmul : Real.sqrt (2 * ρ * D) * Real.sqrt (ρ / (2 * D)) = ρ := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * ρ * D) * (ρ / (2 * D)) = ρ ^ 2 by field_simp [hD.ne'], Real.sqrt_sq hρ.le]
    simp only [c, fastFrontSpeed_apply, r]; linear_combination (Vp / 2 - Vm) * hmul
  rw [layerCubic_eq_mul_branches hρ.ne' hdisc (v ξ)]
  calc
    (D * r * Vp - c) * (r * v ξ * (Vp - v ξ)) - D * r * (2 * v ξ * (r * v ξ * (Vp - v ξ)))
      = D * r ^ 2 * v ξ * (Vp - v ξ) * (Vp - 2 * v ξ) - (c * r) * v ξ * (Vp - v ξ) := by ring
    _ = D * (ρ / (2 * D)) * v ξ * (Vp - v ξ) * (Vp - 2 * v ξ) -
          ρ * (Vp / 2 - Vm) * v ξ * (Vp - v ξ) := by rw [hr_sq, hcr]
    _ = ρ * v ξ * (v ξ - Vm) * (v ξ - Vp) := by field_simp [hD.ne']; ring

theorem deriv_fastFrontQ {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) (ξ : ℝ) :
    deriv (fastFrontQ a δ₂ ρ D w) ξ =
      -ρ * fastFrontProfile a δ₂ ρ D w ξ * (1 - fastFrontProfile a δ₂ ρ D w ξ) *
        (fastFrontProfile a δ₂ ρ D w ξ - a) + δ₂ * fastFrontProfile a δ₂ ρ D w ξ * w :=
  (hasDerivAt_fastFrontQ hρ hD hdisc ξ).deriv

/-- `(fastFrontProfile, fastFrontQ)` solves `SatisfiesPlanarVQODE` at `c = fastFrontSpeed`. -/
theorem fastFront_satisfiesPlanarVQODE {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    SatisfiesPlanarVQODE a δ₂ ρ D (fastFrontSpeed a δ₂ ρ D w) w
      (fastFrontProfile a δ₂ ρ D w) (fastFrontQ a δ₂ ρ D w) := by
  refine ⟨fun ξ ↦ (hasDerivAt_fastFrontProfile a δ₂ ρ D w ξ).differentiableAt,
    fun ξ ↦ (hasDerivAt_fastFrontQ hρ hD hdisc ξ).differentiableAt, fun ξ ↦ ⟨?_, ?_⟩⟩
  · rw [fastFrontQ_apply]; field_simp [hD.ne']; ring
  · exact deriv_fastFrontQ hρ hD hdisc ξ

/-- Explicit fast heteroclinic orbit `(v₁, q₁)` in the subspace `u = 1 - δ₁ * w`. -/
theorem fastFront1_satisfiesLayerODE {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < κ + δ₁ * w) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    SatisfiesLayerODE a κ δ₁ δ₂ ρ (fastFrontSpeed a δ₂ ρ (κ + δ₁ * w) w) w
      (fun _ ↦ 1 - δ₁ * w)
      (fastFrontProfile a δ₂ ρ (κ + δ₁ * w) w)
      (fastFrontQ a δ₂ ρ (κ + δ₁ * w) w) :=
  satisfiesLayerODE_of_u_const_eq_sub (fastFront_satisfiesPlanarVQODE hρ hD hdisc)

/-- Explicit fast heteroclinic orbit `(v₀, q₀)` in the subspace `u = 0`. -/
theorem fastFront0_satisfiesLayerODE {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < 1 + κ) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) :
    SatisfiesLayerODE a κ δ₁ δ₂ ρ (fastFrontSpeed a δ₂ ρ (1 + κ) w) w
      (fun _ ↦ 0)
      (fastFrontProfile a δ₂ ρ (1 + κ) w)
      (fastFrontQ a δ₂ ρ (1 + κ) w) :=
  satisfiesLayerODE_of_u_zero (fastFront_satisfiesPlanarVQODE hρ hD hdisc)

theorem tendsto_fastFrontProfile_atBot {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    Tendsto (fastFrontProfile a δ₂ ρ D w) atBot (𝓝 0) := by
  have hk : 0 < (vPlusBranch a δ₂ ρ w / 2) * Real.sqrt (ρ / (2 * D)) :=
    mul_pos (half_pos hV) (Real.sqrt_pos.mpr (by positivity))
  have hlim := (tendsto_const_nhds (x := vPlusBranch a δ₂ ρ w / 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hk)))
  change Tendsto (fastFrontProfile a δ₂ ρ D w) atBot
    (𝓝 (vPlusBranch a δ₂ ρ w / 2 * (1 + (-1)))) at hlim
  simpa only [add_neg_cancel, mul_zero] using hlim

theorem tendsto_fastFrontProfile_atTop {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    Tendsto (fastFrontProfile a δ₂ ρ D w) atTop (𝓝 (vPlusBranch a δ₂ ρ w)) := by
  have hk : 0 < (vPlusBranch a δ₂ ρ w / 2) * Real.sqrt (ρ / (2 * D)) :=
    mul_pos (half_pos hV) (Real.sqrt_pos.mpr (by positivity))
  have hlim := (tendsto_const_nhds (x := vPlusBranch a δ₂ ρ w / 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hk)))
  change Tendsto (fastFrontProfile a δ₂ ρ D w) atTop
    (𝓝 (vPlusBranch a δ₂ ρ w / 2 * (1 + 1))) at hlim
  rwa [show vPlusBranch a δ₂ ρ w / 2 * (1 + 1) = vPlusBranch a δ₂ ρ w by ring] at hlim

private lemma tendsto_fastFrontQ_of {a δ₂ ρ D w L : ℝ} {f : Filter ℝ}
    (hv : Tendsto (fastFrontProfile a δ₂ ρ D w) f (𝓝 L)) :
    Tendsto (fastFrontQ a δ₂ ρ D w) f
      (𝓝 (D * Real.sqrt (ρ / (2 * D)) * L * (vPlusBranch a δ₂ ρ w - L) -
        fastFrontSpeed a δ₂ ρ D w * L)) := by
  rw [show fastFrontQ a δ₂ ρ D w = _ from funext (fastFrontQ_eq a δ₂ ρ D w)]
  exact (((tendsto_const_nhds.mul hv).mul (tendsto_const_nhds.sub hv)).sub
    (tendsto_const_nhds.mul hv))

theorem tendsto_fastFrontQ_atBot {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    Tendsto (fastFrontQ a δ₂ ρ D w) atBot (𝓝 0) := by
  have h := tendsto_fastFrontQ_of (tendsto_fastFrontProfile_atBot (a := a) (δ₂ := δ₂) hρ hD hV)
  rwa [show D * Real.sqrt (ρ / (2 * D)) * 0 * (vPlusBranch a δ₂ ρ w - 0) -
    fastFrontSpeed a δ₂ ρ D w * 0 = 0 by ring] at h

theorem tendsto_fastFrontQ_atTop {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    Tendsto (fastFrontQ a δ₂ ρ D w) atTop
      (𝓝 (-fastFrontSpeed a δ₂ ρ D w * vPlusBranch a δ₂ ρ w)) := by
  have h := tendsto_fastFrontQ_of (tendsto_fastFrontProfile_atTop (a := a) (δ₂ := δ₂) hρ hD hV)
  rwa [show D * Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w *
      (vPlusBranch a δ₂ ρ w - vPlusBranch a δ₂ ρ w) -
      fastFrontSpeed a δ₂ ρ D w * vPlusBranch a δ₂ ρ w =
    -fastFrontSpeed a δ₂ ρ D w * vPlusBranch a δ₂ ρ w by ring] at h

theorem fastFrontProfile_le_exp_of_nonpos {a δ₂ ρ D w : ℝ} (hV : 0 ≤ vPlusBranch a δ₂ ρ w)
    (ξ : ℝ) :
    fastFrontProfile a δ₂ ρ D w ξ ≤
      vPlusBranch a δ₂ ρ w * Real.exp (vPlusBranch a δ₂ ρ w * Real.sqrt (ρ / (2 * D)) * ξ) := by
  set V := vPlusBranch a δ₂ ρ w
  set k := (V / 2) * Real.sqrt (ρ / (2 * D))
  have hle := Real.one_add_tanh_le (k * ξ)
  have h2k : 2 * (k * ξ) = V * Real.sqrt (ρ / (2 * D)) * ξ := by simp only [k]; ring
  rw [fastFrontProfile_apply, ← h2k]
  calc
    (V / 2) * (1 + Real.tanh (k * ξ)) ≤ (V / 2) * (2 * Real.exp (2 * (k * ξ))) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    _ = V * Real.exp (2 * (k * ξ)) := by ring

theorem vPlusBranch_sub_fastFrontProfile_le_exp_of_nonneg {a δ₂ ρ D w : ℝ}
    (hV : 0 ≤ vPlusBranch a δ₂ ρ w) (ξ : ℝ) :
    vPlusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w ξ ≤
      vPlusBranch a δ₂ ρ w *
        Real.exp (-(vPlusBranch a δ₂ ρ w * Real.sqrt (ρ / (2 * D)) * ξ)) := by
  set V := vPlusBranch a δ₂ ρ w
  set k := (V / 2) * Real.sqrt (ρ / (2 * D))
  have hle := Real.one_sub_tanh_le (k * ξ)
  have h2k : -(2 * (k * ξ)) = -(V * Real.sqrt (ρ / (2 * D)) * ξ) := by simp only [k]; ring
  have hsub : V - fastFrontProfile a δ₂ ρ D w ξ = (V / 2) * (1 - Real.tanh (k * ξ)) := by
    simp only [fastFrontProfile_apply]; ring
  rw [hsub, ← h2k]
  calc
    (V / 2) * (1 - Real.tanh (k * ξ)) ≤ (V / 2) * (2 * Real.exp (-(2 * (k * ξ)))) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    _ = V * Real.exp (-(2 * (k * ξ))) := by ring

theorem deriv_fastFrontProfile_le_exp {a δ₂ ρ D w : ℝ} (hV : 0 < vPlusBranch a δ₂ ρ w) (ξ : ℝ) :
    deriv (fastFrontProfile a δ₂ ρ D w) ξ ≤
      Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2 *
        Real.exp (-(vPlusBranch a δ₂ ρ w * Real.sqrt (ρ / (2 * D)) * |ξ|)) := by
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV ξ
  set V := vPlusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D))
  set v := fastFrontProfile a δ₂ ρ D w
  rw [deriv_fastFrontProfile]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases le_total ξ 0 with hle | hge
  · have hv := fastFrontProfile_le_exp_of_nonpos (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w)
      hV.le ξ
    rw [abs_of_nonpos hle, mul_neg, neg_neg]
    calc
      r * v ξ * (V - v ξ) ≤ r * (V * Real.exp (V * r * ξ)) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv hr) (by linarith [hm.1])
          (by linarith [hm.2]) (by positivity)
      _ = r * V ^ 2 * Real.exp (V * r * ξ) := by ring
  · have hd := vPlusBranch_sub_fastFrontProfile_le_exp_of_nonneg (a := a) (δ₂ := δ₂) (ρ := ρ)
      (D := D) (w := w) hV.le ξ
    rw [abs_of_nonneg hge]
    calc
      r * v ξ * (V - v ξ) ≤ r * V * (V * Real.exp (-(V * r * ξ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm.2.le hr) hd (by linarith [hm.2]) (by positivity)
      _ = r * V ^ 2 * Real.exp (-(V * r * ξ)) := by ring

end ExplicitFastFronts

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness at `(a, κ, δ₁, δ₂, ρ, w) = (1/4, 1/10, 1/2, 1/10, 1, 1/2)`
verifying existence of both fast heteroclinic layer fronts `(v₁, q₁)` and `(v₀, q₀)` and normal
hyperbolicity of the critical manifolds away from the transcritical and fold curves. -/
theorem layerFront_nonvacuity_witness :
    SatisfiesLayerODE (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1
      (fastFrontSpeed (1 / 4) (1 / 10) 1 (1 / 10 + (1 / 2) * (1 / 2)) (1 / 2)) (1 / 2)
      (fun _ ↦ 1 - (1 / 2) * (1 / 2))
      (fastFrontProfile (1 / 4) (1 / 10) 1 (1 / 10 + (1 / 2) * (1 / 2)) (1 / 2))
      (fastFrontQ (1 / 4) (1 / 10) 1 (1 / 10 + (1 / 2) * (1 / 2)) (1 / 2)) ∧
    SatisfiesLayerODE (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1
      (fastFrontSpeed (1 / 4) (1 / 10) 1 (1 + 1 / 10) (1 / 2)) (1 / 2)
      (fun _ ↦ 0)
      (fastFrontProfile (1 / 4) (1 / 10) 1 (1 + 1 / 10) (1 / 2))
      (fastFrontQ (1 / 4) (1 / 10) 1 (1 + 1 / 10) (1 / 2)) ∧
    ((layerVQBlock (1 / 4) (1 / 10) (1 / 10) 1
      (fastFrontSpeed (1 / 4) (1 / 10) 1 (1 / 10 + (1 / 2) * (1 / 2)) (1 / 2))
      (1 / 2) (1 - (1 / 2) * (1 / 2)) (vPlusBranch (1 / 4) (1 / 10) 1 (1 / 2))).det < 0) := by
  have hfold : 4 * (1 / 10 : ℝ) * (1 / 2) < 1 * (1 - 1 / 4) ^ 2 := by norm_num
  have hdisc := layerDisc_pos_of_lt (a := 1 / 4) (δ₂ := 1 / 10) (w := 1 / 2) one_pos hfold
  exact ⟨fastFront1_satisfiesLayerODE one_pos (by norm_num) hdisc.le,
    fastFront0_satisfiesLayerODE one_pos (by norm_num) hdisc.le,
    (layerVQBlock_saddle_plus (by norm_num) one_pos hfold (by norm_num)).1⟩

end NonVacuity

end

end Papers.arxiv_2408_16172
